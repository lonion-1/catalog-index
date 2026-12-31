#!/usr/bin/env python3
"""Polite catalog index crawler. Stdlib only, robots-respecting, low rate."""
import hashlib, html, json, math, os, re, signal, sys, threading, time, tomllib
import urllib.request, urllib.robotparser, urllib.error
from collections import Counter, deque
from urllib.parse import urlparse, urljoin, quote_plus, unquote
from dom import parse, products_from_jsonld, sitemap_urls
from detect import detect

UA = "CatalogIndex/1.0 (polite catalog indexer)"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _cfg_file:
    CFG = tomllib.load(_cfg_file)
RUN, FILT, DISC = CFG["run"], CFG["filter"], CFG["discovery"]
SEEDS = CFG.get("seeds", {})
RATES = {k.upper(): float(v) for k, v in CFG.get("currency_rates", {"USD": 1.0}).items()}

START_TS = time.time()
RUN_SECONDS = int(os.environ.get("MINUTES") or RUN["minutes"]) * 60
DEADLINE = START_TS + RUN_SECONDS
_margin = min(RUN["deadline_margin_seconds"], max(0.0, RUN_SECONDS * 0.1))
SOFT_DEADLINE = DEADLINE - _margin
MAX_STORES = int(os.environ.get("MAX_STORES") or RUN["max_stores"])
SEEN_FILE = os.environ.get("SEEN_FILE") or RUN["seen_file"]
DEDUP_SALT = os.environ.get("DEDUP_SALT", "")
OUT = open(os.environ.get("OUT", "out.jsonl"), "a", encoding="utf-8")
_robots = {}
_last_progress_ts = START_TS

STATS = {
    "discovered": 0,
    "seed_candidates": 0,
    "skipped_seen": 0,
    "analyzed": 0,
    "fetch_ok": 0,
    "fetch_blocked": 0,
    "robots_blocked": 0,
    "http_blocked": 0,
    "captcha_blocked": 0,
    "fetch_timeout": 0,
    "fetch_err": 0,
    "img_ok": 0,
    "img_err": 0,
    "snowball_queued": 0,
    "snowball_analyzed": 0,
    "errors": 0,
}

IGNORE_EMAILS = tuple(s.lower() for s in FILT["ignore_email_substrings"])
SKIP_IMG_PATS = tuple(s.lower() for s in FILT["skip_image_patterns"])
CONTACT_KWS = tuple(s.lower() for s in FILT["contact_keywords"])
CATALOG_KWS = tuple(s.lower() for s in FILT["catalog_keywords"])
PRODUCT_PATS = tuple(s.lower() for s in FILT["product_url_patterns"])
MANNEQUIN_KWS = tuple(s.lower() for s in FILT["mannequin_keywords"])
HUMAN_BODY_KWS = tuple(s.lower() for s in FILT["human_body_keywords"])
HUMAN_ALT_KWS = tuple(s.lower() for s in FILT["human_alt_keywords"])
CAPTCHA_PATS = tuple(s.lower() for s in DISC["captcha_patterns"])
SEED_KWS = tuple(k.lower() for k in SEEDS.get("seed_keywords", []))
SEED_FOLLOW_KWS = tuple(k.lower() for k in SEEDS.get("seed_follow_keywords", []))

class _DeadlineTimeout(TimeoutError):
    pass

def _alarm_handler(signum, frame):
    raise _DeadlineTimeout("request melebihi batas wall-clock")

def _log(msg):
    print(msg, flush=True)

def _maybe_progress(force=False):
    global _last_progress_ts
    now = time.time()
    if not force and (now - _last_progress_ts) < RUN["progress_every_seconds"]:
        return
    _last_progress_ts = now
    elapsed = int(now - START_TS)
    _log(
        f"[progress] t={elapsed}s disc={STATS['discovered']} seen_skip={STATS['skipped_seen']} "
        f"analyzed={STATS['analyzed']} ok={STATS['fetch_ok']} blk={STATS['fetch_blocked']} "
        f"(rob={STATS['robots_blocked']} http={STATS['http_blocked']} cap={STATS['captcha_blocked']}) "
        f"to={STATS['fetch_timeout']} err={STATS['fetch_err']} img={STATS['img_ok']}/{STATS['img_err']}"
    )

def _sleep_until(seconds, deadline):
    if seconds <= 0:
        return
    rem = deadline - time.time()
    if rem <= 0:
        return
    time.sleep(min(seconds, rem))

def _http_read(req, timeout, max_bytes, deadline=None, accept_check=None):
    # Bungkus request dengan timeout soket, batas chunk monotonic, dan SIGALRM di Linux
    eff_deadline = DEADLINE if deadline is None else min(DEADLINE, deadline)
    remaining = eff_deadline - time.time()
    if remaining <= 0:
        raise _DeadlineTimeout("deadline tercapai")
    eff_timeout = max(1, min(math.ceil(timeout), math.ceil(remaining)))
    use_alarm = (
        hasattr(signal, "SIGALRM")
        and threading.current_thread() is threading.main_thread()
    )
    old_handler = None
    req_deadline = time.monotonic() + eff_timeout + 1.0
    try:
        if use_alarm:
            old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
            signal.alarm(eff_timeout + 2)
        with urllib.request.urlopen(req, timeout=eff_timeout) as r:
            status = r.status
            headers = r.headers
            if accept_check is not None and not accept_check(headers):
                return status, headers, b"", False
            chunks = []
            total = 0
            while total < max_bytes:
                if time.monotonic() > req_deadline or time.time() >= eff_deadline:
                    break
                chunk = r.read(min(32768, max_bytes - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
            return status, headers, b"".join(chunks), True
    finally:
        if use_alarm:
            signal.alarm(0)
            if old_handler is not None:
                signal.signal(signal.SIGALRM, old_handler)

def _hash_key(key):
    raw = f"{DEDUP_SALT}:{key.lower()}"
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()

def _load_seen(path):
    if not path or not os.path.exists(path):
        return {}
    out = {}
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                h = line.strip().lower()
                if len(h) == 64:
                    out[h] = None
    except OSError:
        pass
    return out

def _save_seen(path, seen_dict, limit):
    # Simpan hash secara atomik dengan batas jumlah entri terbaru
    if not path:
        return
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    keys = list(seen_dict.keys())
    if len(keys) > limit:
        keys = keys[-limit:]
    tmp_path = f"{path}.tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        for k in keys:
            f.write(k + "\n")
    os.replace(tmp_path, path)

def _safe_urlparse(url):
    try:
        return urlparse(url)
    except ValueError:
        return None

def _allowed(url, deadline=None):
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return False
    host = parsed.netloc.lower()
    if host not in _robots:
        rp = urllib.robotparser.RobotFileParser()
        robots_url = f"{parsed.scheme}://{host}/robots.txt"
        rp.set_url(robots_url)
        try:
            req = urllib.request.Request(robots_url, headers={"User-Agent": UA})
            _, _, raw_bytes, _ = _http_read(req, RUN["robots_timeout_seconds"], 100_000, deadline=deadline)
            rp.parse(raw_bytes.decode(errors="ignore").splitlines())
        except urllib.error.HTTPError as e:
            if e.code in (401, 403):
                # Sesuai RFC 9309: 401/403 pada robots.txt berarti blokir akses
                rp.parse(["User-agent: *", "Disallow: /"])
            else:
                rp = None
        except Exception:
            rp = None
        _robots[host] = rp
    rp = _robots[host]
    if rp is not None and not rp.can_fetch(UA, url):
        STATS["robots_blocked"] += 1
        STATS["fetch_blocked"] += 1
        return False
    return True

def fetch_ex(url, accept_types=("html", "xhtml", "json", "xml", "rss"), deadline=None):
    eff_deadline = SOFT_DEADLINE if deadline is None else min(SOFT_DEADLINE, deadline)
    if time.time() >= eff_deadline:
        return None, "", "deadline"
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None, "", "invalid_url"
    if not _allowed(url, deadline=eff_deadline):
        return None, "", "robots"
    _sleep_until(RUN["delay_seconds"], eff_deadline)
    if time.time() >= eff_deadline:
        return None, "", "deadline"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": UA,
            "Accept-Language": "en",
            "Accept": "text/html,application/xhtml+xml,application/xml,application/json;q=0.9,*/*;q=0.8",
        },
    )

    def _ct_ok(headers):
        ct = (headers.get("Content-Type") or "").lower().split(";")[0].strip()
        return (not ct) or (not accept_types) or any(t in ct for t in accept_types)

    try:
        status, _, raw_bytes, accepted = _http_read(
            req,
            RUN["timeout_seconds"],
            RUN["max_body_bytes"],
            deadline=eff_deadline,
            accept_check=_ct_ok,
        )
        STATS["fetch_ok"] += 1
        if not accepted:
            return status, "", "filtered_ct"
        return status, raw_bytes.decode(errors="ignore"), "ok"
    except Exception as e:
        code = getattr(e, "code", None)
        reason_obj = getattr(e, "reason", None)
        is_timeout = isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(
            reason_obj, (TimeoutError, _DeadlineTimeout)
        )
        if code in (401, 403, 429):
            STATS["http_blocked"] += 1
            STATS["fetch_blocked"] += 1
            return code, "", "http_blocked"
        if is_timeout:
            STATS["fetch_timeout"] += 1
            return code, "", "timeout"
        STATS["fetch_err"] += 1
        return code, "", "error"

def fetch(url, accept_types=("html", "xhtml", "json", "xml", "rss")):
    status, body, reason = fetch_ex(url, accept_types=accept_types)
    if status == 200 or body:
        return status, body
    return status, "" if reason in ("deadline", "filtered_ct", "ok") else reason

def fetch_image(url):
    # Unduh gambar dengan batas wall-clock, robots.txt, delay, dan cek Content-Type image/*
    if time.time() >= SOFT_DEADLINE:
        return None
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None
    if not _allowed(url, deadline=SOFT_DEADLINE):
        return None
    _sleep_until(RUN["image_delay_seconds"], SOFT_DEADLINE)
    if time.time() >= SOFT_DEADLINE:
        return None
    req = urllib.request.Request(
        url,
        headers={"User-Agent": UA, "Accept": "image/avif,image/webp,image/apng,image/*,*/*;q=0.8"},
    )

    def _is_img(headers):
        ct = (headers.get("Content-Type") or "").lower().split(";")[0].strip()
        return (not ct) or ct.startswith("image/")

    try:
        _, _, raw_bytes, accepted = _http_read(
            req,
            RUN["timeout_seconds"],
            RUN["max_image_bytes"],
            deadline=SOFT_DEADLINE,
            accept_check=_is_img,
        )
        if not accepted or not raw_bytes:
            return None
        STATS["img_ok"] += 1
        return raw_bytes
    except Exception as e:
        code = getattr(e, "code", None)
        reason_obj = getattr(e, "reason", None)
        if code in (401, 403, 429):
            STATS["http_blocked"] += 1
            STATS["fetch_blocked"] += 1
        elif isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(
            reason_obj, (TimeoutError, _DeadlineTimeout)
        ):
            STATS["fetch_timeout"] += 1
            STATS["img_err"] += 1
        else:
            STATS["img_err"] += 1
        return None

def links(base, body):
    out = []
    for m in re.finditer(r'href=["\']([^"\']+)["\']', body, re.I):
        u = urljoin(base, html.unescape(m.group(1)))
        if u.startswith(("http://", "https://")):
            out.append(u.split("#")[0])
    return out

def _seed_hosts():
    hosts = set()
    for seed in SEEDS.get("stores", []):
        p = _safe_urlparse(seed)
        if p and p.netloc:
            hosts.add(p.netloc.lower().removeprefix("www."))
    return hosts

def _looks_like_captcha(body):
    low = body.lower()
    return any(p in low for p in CAPTCHA_PATS)

def _collect_seed_candidates(seed_deadline, max_cap):
    # Panen tautan eksternal dari toko benih + maks N halaman referensi internal per benih
    stores = SEEDS.get("stores", [])
    collected = []
    _log(f"[phase] seed start ({len(stores)} stores, cap={max_cap})")
    for idx, seed in enumerate(stores, 1):
        if time.time() >= seed_deadline or len(collected) >= max_cap:
            _log(f"[phase] seed stop awal di {idx - 1}/{len(stores)} (batas waktu/kapasitas)")
            break
        sp = _safe_urlparse(seed)
        seed_host = sp.netloc.lower().removeprefix("www.") if sp else ""
        queue = [seed]
        visited = set()
        followed = 0
        seed_found = 0
        first_status = "-"
        first_reason = "-"
        while queue and time.time() < seed_deadline and len(collected) < max_cap:
            cur = queue.pop(0)
            if cur in visited:
                continue
            visited.add(cur)
            status, body, reason = fetch_ex(cur, accept_types=("html", "xhtml"), deadline=seed_deadline)
            if first_status == "-":
                first_status = str(status)
                first_reason = reason
            if status != 200 or not body:
                continue
            dom = parse(cur, body)
            for link in dom.links:
                u, ctx = link["url"], (link["text"] + " " + link["url"]).lower()
                p = _safe_urlparse(u)
                if not p or p.scheme not in ("http", "https"):
                    continue
                host = p.netloc.lower().removeprefix("www.")
                if not host:
                    continue
                if host != seed_host:
                    if any(k in ctx for k in SEED_KWS):
                        collected.append(u)
                        seed_found += 1
                elif followed < RUN["max_seed_follow_pages"]:
                    lu = u.lower()
                    if (
                        u not in visited
                        and u not in queue
                        and not any(x in lu for x in (".css", ".js", ".png", ".jpg", ".jpeg", ".webp", ".svg"))
                        and any(k in ctx for k in SEED_FOLLOW_KWS)
                    ):
                        queue.append(u)
                        followed += 1
        _log(f"[seed] {idx}/{len(stores)} status={first_status} reason={first_reason} links={seed_found}")
    _log(f"[phase] seed done (raw_links={len(collected)})")
    return collected

def _normalize_candidate(u, skip_domains, skip_subs, skip_seed_hosts):
    p = _safe_urlparse(u)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return None, None
    host = p.netloc.lower().removeprefix("www.")
    if any(host == d or host.endswith("." + d) for d in skip_domains):
        return None, None
    if any(x in host for x in skip_subs):
        return None, None
    if host in skip_seed_hosts:
        return None, None
    etsy_match = re.search(r'etsy\.com/shop/([A-Za-z0-9_-]+)', u, re.I)
    if etsy_match:
        slug = etsy_match.group(1)
        return f"etsy.com/shop/{slug.lower()}", f"https://www.etsy.com/shop/{slug}"
    return host, f"https://{host}/"

def _engine_host(tpl):
    sample = tpl.format(q="test", p=0, p20=1, p30=0)
    p = _safe_urlparse(sample)
    return p.netloc.lower() if p and p.netloc else "unknown"

def _trip_engine(st, reason):
    if not st["tripped"]:
        st["tripped"] = True
        st["trip_reason"] = reason
        _log(
            f"[engine] idx={st['idx']} host={st['host']} TRIPPED reason={reason} "
            f"(ok={st['ok']} rob={st['robots']} http={st['http_blk']} cap={st['captcha']} err={st['err']})"
        )

def discover(seen_hashes, engine_state):
    seen_session = set()
    skip_domains = [d.lower() for d in DISC["skip_domains"]]
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()

    def _emit_batch(urls, is_seed=False):
        raw_valid = 0
        emitted = []
        for raw_u in urls:
            key, target_url = _normalize_candidate(raw_u, skip_domains, skip_subs, skip_seed_hosts)
            if not key:
                continue
            raw_valid += 1
            kh = _hash_key(key)
            if kh in seen_session:
                continue
            seen_session.add(kh)
            if kh in seen_hashes:
                STATS["skipped_seen"] += 1
                continue
            STATS["discovered"] += 1
            if is_seed:
                STATS["seed_candidates"] += 1
            emitted.append((kh, target_url))
        return raw_valid, emitted

    # Fase 1: Toko benih dengan batas waktu tersendiri supaya tidak memakan jatah query
    seed_budget = min(RUN["seed_max_seconds"], max(15.0, (SOFT_DEADLINE - START_TS) * RUN["seed_budget_fraction"]))
    seed_deadline = min(SOFT_DEADLINE, time.time() + seed_budget)
    seed_cap = max(MAX_STORES * 3, 20)
    seed_raw = _collect_seed_candidates(seed_deadline, seed_cap)
    _, seed_emitted = _emit_batch(seed_raw, is_seed=True)
    _log(f"[phase] seed yielding {len(seed_emitted)} kandidat baru")
    for item in seed_emitted:
        yield item

    # Fase 2: Search engine dengan circuit-breaker & rotasi page -> query
    engines = SEEDS.get("engines", [])
    queries = DISC["queries"]
    dead_q_e = set()
    max_blk = RUN["engine_max_consecutive_blocks"]
    max_cap = RUN["engine_max_consecutive_captcha"]
    max_err = RUN["engine_max_consecutive_errors"]
    max_emp = RUN["engine_max_consecutive_empty"]

    _log(f"[phase] queries start ({len(queries)} queries x {RUN['pages_per_query']} pages x {len(engines)} engines)")
    for page in range(RUN["pages_per_query"]):
        if time.time() >= SOFT_DEADLINE:
            return
        if all(st["tripped"] for st in engine_state):
            _log("[phase] semua engine sudah trip circuit-breaker; akhiri fase query")
            return
        for q_idx, q in enumerate(queries):
            if time.time() >= SOFT_DEADLINE:
                return
            for eng_idx, tpl in enumerate(engines):
                if time.time() >= SOFT_DEADLINE:
                    return
                st = engine_state[eng_idx]
                if st["tripped"] or (q_idx, eng_idx) in dead_q_e:
                    continue
                url = tpl.format(q=quote_plus(q), p=page, p20=page * 20 + 1, p30=page * 30)
                status, body, reason = fetch_ex(url, accept_types=("html", "xhtml", "xml", "rss"))
                if reason == "deadline":
                    return
                if reason == "robots":
                    st["robots"] += 1
                    st["c_blk"] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_blk"] >= max_blk:
                        _trip_engine(st, "robots")
                    continue
                if reason == "http_blocked":
                    st["http_blk"] += 1
                    st["c_blk"] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_blk"] >= max_blk:
                        _trip_engine(st, f"http_{status}")
                    continue
                if reason in ("timeout", "error") or status != 200 or not body:
                    st["err"] += 1
                    st["c_err"] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_err"] >= max_err:
                        _trip_engine(st, reason if reason != "ok" else f"status_{status}")
                    continue

                found = []
                found += [unquote(html.unescape(x)) for x in re.findall(r'uddg=([^&"]+)', body)]
                found += [
                    html.unescape(x.strip())
                    for x in re.findall(
                        r'<link>\s*(?:<!\[CDATA\[)?(https?://[^<\]]+?)(?:\]\]>)?\s*</link>',
                        body,
                        re.I,
                    )
                ]
                found += links(url, body)
                raw_valid, emitted = _emit_batch(found, is_seed=False)
                if raw_valid == 0:
                    dead_q_e.add((q_idx, eng_idx))
                    if _looks_like_captcha(body):
                        STATS["captcha_blocked"] += 1
                        STATS["fetch_blocked"] += 1
                        st["captcha"] += 1
                        st["c_cap"] += 1
                        if st["c_cap"] >= max_cap:
                            _trip_engine(st, "captcha")
                    else:
                        st["empty"] += 1
                        st["c_empty"] += 1
                        if st["c_empty"] >= max_emp:
                            _trip_engine(st, "empty_results")
                    continue

                st["ok"] += 1
                st["c_blk"] = 0
                st["c_cap"] = 0
                st["c_err"] = 0
                st["c_empty"] = 0
                for item in emitted:
                    yield item
            _maybe_progress()

PRICE = re.compile(
    r'(A\$|C\$|€|£|\$|\b(?:USD|EUR|GBP|AUD|CAD|SGD|NZD|IDR|Rp)\b)\s?([\d][\d.,]*)',
    re.I,
)
SYMBOL_TO_CURR = {
    "$": "USD", "usd": "USD",
    "€": "EUR", "eur": "EUR",
    "£": "GBP", "gbp": "GBP",
    "a$": "AUD", "aud": "AUD",
    "c$": "CAD", "cad": "CAD",
    "sgd": "SGD", "nzd": "NZD",
    "rp": "IDR", "idr": "IDR",
}
EMAIL = re.compile(r'[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,24}')
IG = re.compile(r'instagram\.com/([\w.]+)|@([\w.]{3,30})\s+(?:on\s+)?(?:instagram|ig)\b', re.I)

def _normalize_number(raw, currency="USD"):
    s = raw.strip().rstrip(".,").replace(" ", "")
    if not s:
        return None
    if currency == "IDR":
        s = s.replace(".", "").replace(",", "")
        return float(s) if s.isdigit() else None
    if "," in s and "." in s:
        if s.rfind(",") > s.rfind("."):
            # Format Eropa: 1.250,00
            s = s.replace(".", "").replace(",", ".")
        else:
            # Format US/UK: 1,250.00
            s = s.replace(",", "")
    elif "," in s:
        if re.fullmatch(r"\d+,\d{2}", s):
            s = s.replace(",", ".")
        else:
            s = s.replace(",", "")
    elif "." in s and re.fullmatch(r"\d{1,3}(?:\.\d{3})+", s):
        # Format ribuan titik tanpa desimal (mis. 1.200)
        s = s.replace(".", "")
    try:
        return float(s)
    except ValueError:
        return None

def _to_usd(amount, currency):
    if amount is None:
        return None
    code = (currency or "USD").upper().strip()
    rate = RATES.get(code)
    if not rate or rate <= 0:
        return None
    return round(amount / rate, 2)

def _clean_email(raw):
    e = raw.strip().lower().strip(".,;:()<>[]\"'")
    e = re.sub(r'^(?:u003e|%20)+', '', e)
    if not e or "@" not in e:
        return None
    local, _, domain = e.partition("@")
    if not local or not domain or "." not in domain:
        return None
    tld = domain.rsplit(".", 1)[-1]
    if not tld.isalpha() or len(tld) < 2:
        return None
    if any(sub in e for sub in IGNORE_EMAILS):
        return None
    return e

def _is_candidate_image(im):
    src = (im.get("src") or "").strip()
    if not src.startswith(("http://", "https://")):
        return False
    low = (src + " " + (im.get("alt") or "")).lower()
    return not any(p in low for p in SKIP_IMG_PATS)

def analyze(start, snowball_out=None):
    sp = _safe_urlparse(start)
    if not sp:
        return None
    base_host = sp.netloc.lower().removeprefix("www.")
    origin = f"{sp.scheme}://{sp.netloc}"

    pages, visited = [], set()
    prod_queue, cat_queue, contact_queue = [], [], []
    queued = {start}
    img_seen = set()
    ext_candidates = []

    prices_usd = []
    jsonld_currencies = Counter()
    text_currencies = Counter()
    emails, igs = set(), set()
    mannequin = human = 0
    detected = {
        "face": 0.0,
        "hand": 0.0,
        "person": 0.0,
        "skin_ratio": 0.0,
        "mannequin_likely": False,
        "mannequin_hits": 0,
        "human_strong_hits": 0,
        "human_soft_hits": 0,
    }
    img_checked = 0
    catalog_urls, product_urls = [], []
    has_product_page = False
    has_contact_page = False
    shopify_json_ok = False
    max_pages = RUN["max_pages_per_store"]
    max_queue = RUN["max_queue_size"]

    def _next_url():
        if not pages:
            return start
        if contact_queue and not has_contact_page and len(pages) >= max_pages - 1:
            return contact_queue.pop(0)
        if prod_queue and not has_product_page:
            return prod_queue.pop(0)
        if cat_queue:
            return cat_queue.pop(0)
        if prod_queue:
            return prod_queue.pop(0)
        if contact_queue:
            return contact_queue.pop(0)
        return None

    while len(pages) < max_pages and time.time() < SOFT_DEADLINE:
        url = _next_url()
        if not url:
            break
        if url in visited:
            continue
        visited.add(url)
        status, body, _ = fetch_ex(url, accept_types=("html", "xhtml"))
        if status != 200 or not body:
            continue
        pages.append(url)
        low_url = url.lower()
        if any(p in low_url for p in PRODUCT_PATS):
            has_product_page = True
        if any(k in low_url for k in CONTACT_KWS):
            has_contact_page = True

        dom = parse(url, body)

        # Sebar pemeriksaan gambar di beberapa halaman (bukan cuma homepage)
        page_img_checked = 0
        for im in dom.images:
            if (
                time.time() >= SOFT_DEADLINE
                or img_checked >= RUN["max_images_per_store"]
                or page_img_checked >= RUN["max_images_per_page"]
            ):
                break
            if not _is_candidate_image(im):
                continue
            src = im["src"]
            if src in img_seen:
                continue
            img_seen.add(src)
            try:
                data = fetch_image(src)
                if not data:
                    continue
                d = detect(data, min_dim=RUN["min_image_dim"])
                img_checked += 1
                page_img_checked += 1
                for k in ("face", "hand", "person", "skin_ratio"):
                    detected[k] = max(detected[k], d[k])
                if d["mannequin_likely"]:
                    detected["mannequin_hits"] += 1
                elif d["face"] > 0.6 and d["hand"] > 0.5 and d["person"] > 0.6 and d["skin_ratio"] > 0.05:
                    detected["human_strong_hits"] += 1
                elif max(d["face"], d["person"]) > 0.4:
                    detected["human_soft_hits"] += 1
            except Exception:
                pass

        alt = " ".join((i["alt"] or "").lower() for i in dom.images)
        human += sum(alt.count(k) for k in HUMAN_ALT_KWS)

        text = " ".join(dom.text)
        for p in products_from_jsonld(dom.jsonld):
            curr = (p.get("currency") or "USD").upper().strip()
            raw_price = p.get("price")
            if raw_price is not None:
                n = _normalize_number(str(raw_price), curr)
                usd = _to_usd(n, curr)
                if usd is not None:
                    prices_usd.append(usd)
                    jsonld_currencies[curr] += 1
            purl = p.get("url")
            if purl and purl not in product_urls:
                product_urls.append(purl)

        for m in PRICE.finditer(text):
            curr = SYMBOL_TO_CURR.get(m.group(1).lower())
            if not curr:
                continue
            n = _normalize_number(m.group(2), curr)
            usd = _to_usd(n, curr)
            if usd is not None:
                prices_usd.append(usd)
                text_currencies[curr] += 1

        for raw_e in EMAIL.findall(text):
            ce = _clean_email(raw_e)
            if ce:
                emails.add(ce)

        for m in IG.finditer(body):
            h = (m.group(1) or m.group(2) or "").strip(".")
            if h and h.lower() not in ("p", "reel", "explore", "accounts", "share", "stories"):
                igs.add("@" + h)

        low = body.lower()
        mannequin += sum(low.count(k) for k in MANNEQUIN_KWS)
        human += sum(low.count(k) for k in HUMAN_BODY_KWS)

        for link_item in dom.links:
            u = link_item["url"]
            if u.lower().startswith("mailto:"):
                addr = unquote(u[7:].split("?")[0])
                ce = _clean_email(addr)
                if ce:
                    emails.add(ce)
                continue
            lp = _safe_urlparse(u)
            if not lp or lp.scheme not in ("http", "https"):
                continue
            lhost = lp.netloc.lower().removeprefix("www.")
            if lhost != base_host:
                if (
                    RUN["enable_snowball"]
                    and len(ext_candidates) < RUN["max_snowball_per_store"]
                ):
                    ctx = (link_item["text"] + " " + u).lower()
                    if any(k in ctx for k in SEED_KWS):
                        ext_candidates.append(u)
                continue
            lu = u.lower()
            if any(x in lu for x in (".css", ".js", ".png", ".jpg", ".jpeg", ".webp", ".svg", "${", "/cdn/")):
                continue
            if any(p in lu for p in PRODUCT_PATS):
                if u not in product_urls:
                    product_urls.append(u)
                if u not in visited and u not in queued and len(prod_queue) < max_queue:
                    prod_queue.append(u)
                    queued.add(u)
            elif any(k in lu for k in CONTACT_KWS):
                if u not in catalog_urls:
                    catalog_urls.append(u)
                if u not in visited and u not in queued and len(contact_queue) < max_queue:
                    contact_queue.append(u)
                    queued.add(u)
            elif any(k in lu for k in CATALOG_KWS):
                if u not in catalog_urls:
                    catalog_urls.append(u)
                if u not in visited and u not in queued and len(cat_queue) < max_queue:
                    cat_queue.append(u)
                    queued.add(u)

    if not pages:
        return None

    # Tentukan mata uang toko dominan untuk konversi varian Shopify /products.json
    if jsonld_currencies:
        store_currency = jsonld_currencies.most_common(1)[0][0]
    elif text_currencies:
        store_currency = text_currencies.most_common(1)[0][0]
    else:
        store_currency = "USD"

    if time.time() < SOFT_DEADLINE:
        status, body, _ = fetch_ex(origin + "/products.json?limit=50", accept_types=("json",))
        if status == 200 and body:
            try:
                products = json.loads(body).get("products", [])
                if isinstance(products, list) and products:
                    shopify_json_ok = True
                for p in products:
                    handle = (p.get("handle") or "").strip()
                    if handle:
                        pu = f"{origin}/products/{handle}"
                        if pu not in product_urls:
                            product_urls.append(pu)
                    for v in p.get("variants", []):
                        raw_vp = v.get("price")
                        if raw_vp is None:
                            continue
                        n = _normalize_number(str(raw_vp), store_currency)
                        usd = _to_usd(n, store_currency)
                        if usd is not None:
                            prices_usd.append(usd)
            except Exception:
                pass

    if time.time() < SOFT_DEADLINE:
        status, body, _ = fetch_ex(origin + "/sitemap.xml", accept_types=("xml", "rss", "text/plain"))
        if status == 200 and body:
            sm_urls = sitemap_urls(body)
            sub_sitemaps = []
            for u in sm_urls:
                if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                    product_urls.append(u)
                elif "sitemap_product" in u.lower() and u.lower().endswith(".xml"):
                    sub_sitemaps.append(u)
            if (
                time.time() < SOFT_DEADLINE
                and RUN["follow_product_sitemap"]
                and sub_sitemaps
                and not any(any(p in x.lower() for p in PRODUCT_PATS) for x in product_urls)
            ):
                s2_status, s2_body, _ = fetch_ex(sub_sitemaps[0], accept_types=("xml", "rss", "text/plain"))
                if s2_status == 200 and s2_body:
                    for u in sitemap_urls(s2_body):
                        if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                            product_urls.append(u)

    # Agregasi akhir manekin vs model manusia berdasarkan hitungan per gambar
    detected["mannequin_likely"] = bool(
        detected["mannequin_hits"] > 0
        and detected["human_strong_hits"] == 0
        and detected["mannequin_hits"] >= detected["human_soft_hits"]
    )

    prices = sorted(p for p in prices_usd if FILT["price_floor_usd"] <= p <= FILT["price_ceiling_usd"])
    above = [p for p in prices if p >= FILT["min_price_majority"]]
    band = [p for p in prices if FILT["price_band_low"] <= p <= FILT["price_band_high"]]

    score = 0
    score += 3 if prices and len(above) / len(prices) >= 0.5 else 0
    score += 2 if band else 0
    score += 2 if emails or igs else 0
    score += 2 if mannequin > 0 else 0
    score -= 3 if human > 2 else 0
    # kalibrasi 31 Des: manekin terbaca person; hukum berat hanya bila ada foto manusia kuat
    if detected["human_strong_hits"] > 0:
        score -= 6
    elif detected["human_soft_hits"] > 0 and detected["mannequin_hits"] < detected["human_soft_hits"]:
        score -= 2
    elif detected["mannequin_likely"]:
        pass
    score += 1 if product_urls else 0

    if snowball_out is not None and RUN["enable_snowball"] and score >= FILT["snowball_min_score"]:
        snowball_out.extend(ext_candidates)

    return {
        "store": sp.netloc,
        "start_url": start,
        "pages": pages,
        "catalog_urls": catalog_urls[:8],
        "product_urls": product_urls[:12],
        "price_count": len(prices),
        "price_min": prices[0] if prices else None,
        "price_max": prices[-1] if prices else None,
        "pct_above_150": round(len(above) / len(prices), 2) if prices else 0,
        "band_200_700_count": len(band),
        "currency_hint": store_currency,
        "has_contact_page": has_contact_page,
        "shopify_json_ok": shopify_json_ok,
        "emails": sorted(emails)[:5],
        "instagram": sorted(igs)[:5],
        "mannequin_signals": mannequin,
        "human_signals": human,
        "detected": detected,
        "images_checked": img_checked,
        "score": score,
        "ts": int(time.time()),
    }

def main():
    n = 0
    seen_hashes = _load_seen(SEEN_FILE)
    snowball_queue = deque()
    snowball_seen = set()
    skip_domains = [d.lower() for d in DISC["skip_domains"]]
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()
    engine_state = [
        {
            "idx": i,
            "host": _engine_host(tpl),
            "ok": 0,
            "empty": 0,
            "robots": 0,
            "http_blk": 0,
            "captcha": 0,
            "err": 0,
            "c_blk": 0,
            "c_cap": 0,
            "c_err": 0,
            "c_empty": 0,
            "tripped": False,
            "trip_reason": "",
        }
        for i, tpl in enumerate(SEEDS.get("engines", []))
    ]

    def _enqueue_snowball(raw_urls):
        for raw_u in raw_urls:
            if len(snowball_queue) >= RUN["max_snowball_queue"]:
                return
            key, target_url = _normalize_candidate(raw_u, skip_domains, skip_subs, skip_seed_hosts)
            if not key:
                continue
            kh = _hash_key(key)
            if kh in seen_hashes or kh in snowball_seen:
                continue
            snowball_seen.add(kh)
            snowball_queue.append((kh, target_url))
            STATS["snowball_queued"] += 1

    def _process_store(key_hash, start, from_snowball=False):
        nonlocal n
        t0 = time.time()
        sb_found = []
        try:
            row = analyze(start, snowball_out=sb_found)
        except Exception as e:
            STATS["errors"] += 1
            # Jangan cetak URL/domain kandidat ke log repo publik
            _log(f"[error] analyze #{n + 1} ({type(e).__name__}: {e})")
            return
        if not row:
            return
        OUT.write(json.dumps(row, ensure_ascii=False) + "\n")
        OUT.flush()
        seen_hashes[key_hash] = None
        n += 1
        STATS["analyzed"] = n
        if from_snowball:
            STATS["snowball_analyzed"] += 1
        if sb_found:
            _enqueue_snowball(sb_found)
        d = row["detected"]
        src_tag = "sb" if from_snowball else "disc"
        _log(
            f"[store] #{n} src={src_tag} score={row['score']} prices={row['price_count']} "
            f"imgs={row['images_checked']} man={d['mannequin_hits']} h_strong={d['human_strong_hits']} "
            f"contact={1 if (row['emails'] or row['instagram']) else 0} "
            f"shopify={1 if row['shopify_json_ok'] else 0} dt={int(time.time() - t0)}s"
        )
        _maybe_progress()

    _log(
        f"[start] max_stores={MAX_STORES} minutes={round(RUN_SECONDS / 60, 1)} "
        f"seen_loaded={len(seen_hashes)} salt={'on' if DEDUP_SALT else 'off'}"
    )
    try:
        for key_hash, start in discover(seen_hashes, engine_state):
            if n >= MAX_STORES or time.time() >= SOFT_DEADLINE:
                break
            _process_store(key_hash, start, from_snowball=False)
            if snowball_queue and n < MAX_STORES and time.time() < SOFT_DEADLINE:
                sb_kh, sb_url = snowball_queue.popleft()
                if sb_kh not in seen_hashes:
                    _process_store(sb_kh, sb_url, from_snowball=True)

        while snowball_queue and n < MAX_STORES and time.time() < SOFT_DEADLINE:
            sb_kh, sb_url = snowball_queue.popleft()
            if sb_kh not in seen_hashes:
                _process_store(sb_kh, sb_url, from_snowball=True)
    finally:
        # Simpan state hash deduplikasi, tulis ringkasan, dan tutup file output
        try:
            _save_seen(SEEN_FILE, seen_hashes, RUN["max_seen_entries"])
        except Exception as e:
            _log(f"[error] gagal menyimpan state deduplikasi: {type(e).__name__}: {e}")
        STATS["analyzed"] = n
        STATS["engines"] = [
            {
                "host": st["host"],
                "ok": st["ok"],
                "empty": st["empty"],
                "robots": st["robots"],
                "http_blk": st["http_blk"],
                "captcha": st["captcha"],
                "err": st["err"],
                "tripped": st["tripped"],
                "trip_reason": st["trip_reason"],
            }
            for st in engine_state
        ]
        _maybe_progress(force=True)
        _log(json.dumps({"stats": STATS}))
        OUT.write(json.dumps({"summary": True, "stores": n, "stats": STATS, "ts": int(time.time())}) + "\n")
        OUT.close()

if __name__ == "__main__":
    main()
