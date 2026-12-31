#!/usr/bin/env python3
"""Image-search discovery: thumbnail dulu, detektor ONNX di pintu depan.
Query -> Image Search -> unduh thumbnail -> ONNX -> agregasi & ranking per host
ke queue.jsonl untuk dikonsumsi main.py."""
import gzip, hashlib, html, io, json, math, os, random, re, signal, sys
import threading, time, tomllib, urllib.error, urllib.request
from urllib.parse import quote_plus, urljoin, urlparse

DEFAULT_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _f:
    CFG = tomllib.load(_f)

RUN = CFG.get("run", {})
HTTP = CFG.get("http", {})
DISC = CFG.get("discovery", {})
SEEDS = CFG.get("seeds", {})
IQ = CFG.get("image_queue", {})
THR = IQ.get("thresholds", {})

UA_POOL = list(HTTP.get("user_agents") or RUN.get("user_agents") or [DEFAULT_UA])
LANG_POOL = list(HTTP.get("accept_languages") or RUN.get("accept_languages") or ["en-US,en;q=0.9"])
DEDUP_SALT = os.environ.get("DEDUP_SALT", "")
SEEN_FILE = os.environ.get("SEEN_FILE") or RUN.get("seen_file", "state/seen.sha256")
OUTPUT_FILE = os.environ.get("QUEUE_OUT") or IQ.get("output_file", "queue.jsonl")

_NON_PAGE_EXTS = (".jpg", ".jpeg", ".png", ".webp", ".gif", ".svg", ".avif", ".pdf", ".zip")
_ETSY_SHOP_RE = re.compile(r'etsy\.com/shop/([A-Za-z0-9_-]+)', re.I)


class _DeadlineTimeout(TimeoutError):
    pass


class _SafeDict(dict):
    def __missing__(self, key):
        return ""


def _alarm_handler(signum, frame):
    raise _DeadlineTimeout("batas wall-clock tercapai")


def _use_sigalarm():
    return hasattr(signal, "SIGALRM") and threading.current_thread() is threading.main_thread()


def _log(msg):
    print(msg, flush=True)


def _pick_headers(accept_hdr):
    return {
        "User-Agent": random.choice(UA_POOL),
        "Accept-Language": random.choice(LANG_POOL),
        "Accept": accept_hdr,
    }


def _safe_urlparse(url):
    try:
        return urlparse(url)
    except ValueError:
        return None


def _hash_key(key):
    return hashlib.sha256(f"{DEDUP_SALT}:{key.lower()}".encode("utf-8")).hexdigest()


def _load_seen(path):
    if not path or not os.path.exists(path):
        return set()
    out = set()
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                h = line.strip().lower()
                if len(h) == 64:
                    out.add(h)
    except OSError:
        pass
    return out


def _seed_hosts():
    hosts = set()
    for seed in SEEDS.get("stores", []):
        p = _safe_urlparse(seed)
        if p and p.netloc:
            hosts.add(p.netloc.lower().removeprefix("www."))
    return hosts


def _sleep_until(seconds, deadline):
    if seconds > 0:
        rem = deadline - time.time()
        if rem > 0:
            time.sleep(min(seconds, rem))


def _decode_body(raw_bytes, headers, max_bytes):
    if not raw_bytes:
        return ""
    enc = (headers.get("Content-Encoding") or "").lower().strip() if headers else ""
    if enc == "gzip" or raw_bytes[:2] == b"\x1f\x8b":
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(raw_bytes)) as gz:
                raw_bytes = gz.read(max_bytes)
        except Exception:
            pass
    charset = "utf-8"
    try:
        charset = (headers.get_content_charset() if headers else None) or "utf-8"
    except (AttributeError, LookupError):
        pass
    try:
        return raw_bytes[:max_bytes].decode(charset, errors="ignore")
    except LookupError:
        return raw_bytes[:max_bytes].decode("utf-8", errors="ignore")


def _http_read(url, timeout, max_bytes, deadline, accept_hdr, accept_check=None):
    remaining = deadline - time.time()
    if remaining <= 0:
        raise _DeadlineTimeout("deadline tercapai")
    eff_to = max(1, min(math.ceil(timeout), math.ceil(remaining)))
    use_alarm = _use_sigalarm()
    old_handler = None
    req_deadline = time.monotonic() + eff_to + 1.0
    req = urllib.request.Request(url, headers=_pick_headers(accept_hdr))
    try:
        if use_alarm:
            old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
            signal.alarm(eff_to + 2)
        with urllib.request.urlopen(req, timeout=eff_to) as r:
            if accept_check is not None and not accept_check(r.headers):
                return r.status, r.headers, b"", False
            chunks, total = [], 0
            while total < max_bytes:
                if time.monotonic() > req_deadline or time.time() >= deadline:
                    break
                chunk = r.read(min(32768, max_bytes - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
            return r.status, r.headers, b"".join(chunks), True
    finally:
        if use_alarm:
            signal.alarm(0)
            if old_handler is not None:
                signal.signal(signal.SIGALRM, old_handler)


def _clean_media_url(u):
    u = html.unescape((u or "").strip())
    if not u:
        return ""
    if u.startswith("//"):
        u = urljoin("https://www.bing.com/", u)
    return u if u.startswith(("http://", "https://")) else ""


def _parse_bing_images(body):
    out, local_seen = [], set()

    def _add(murl, turl, purl, title):
        murl = _clean_media_url(murl)
        turl = _clean_media_url(turl)
        purl = html.unescape((purl or "").strip()).split("#")[0]
        if not (murl and turl and purl.startswith(("http://", "https://"))):
            return
        sig = (purl, turl)
        if sig in local_seen:
            return
        local_seen.add(sig)
        out.append({
            "image_url": murl,
            "thumb_url": turl,
            "source_page_url": purl,
            "title": html.unescape(str(title or "")).strip()[:160],
        })

    # Jalur utama: parse JSON utuh di atribut m="{...}" milik Bing Images
    for m in re.finditer(r'\bm="(\{[^"]+\})"', body):
        try:
            obj = json.loads(html.unescape(m.group(1)))
        except Exception:
            continue
        if isinstance(obj, dict):
            _add(obj.get("murl"), obj.get("turl"), obj.get("purl"), obj.get("t"))

    # Fallback jika struktur atribut HTML berubah (pola dari versi awal)
    if not out:
        for chunk in body.split("&quot;purl&quot;:&quot;")[1:]:
            def _pick(key, c=chunk):
                mm = re.search(r'&quot;' + key + r'&quot;:&quot;(.*?)&quot;', c)
                return mm.group(1) if mm else ""
            _add(_pick("murl"), _pick("turl"), chunk.split("&quot;")[0], _pick("t"))
    return out


def bing_images(query, page=0, count=35, deadline=None):
    tpl = IQ.get("bing_url_template", "https://www.bing.com/images/async?q={q}&first={offset}&count={count}")
    url = tpl.format_map(_SafeDict(
        q=quote_plus(query), offset=page * count, count=count, page=page, page1=page + 1,
    ))
    eff_dl = deadline if deadline is not None else time.time() + 25
    timeout = int(IQ.get("query_timeout_seconds", 18))
    max_bytes = int(IQ.get("max_body_bytes", 600_000))
    status, hdrs, raw, _ = _http_read(
        url, timeout, max_bytes, eff_dl,
        "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    )
    if status != 200 or not raw:
        raise RuntimeError(f"http_{status}")
    return _parse_bing_images(_decode_body(raw, hdrs, max_bytes))


def _normalize_candidate(url, skip_domains, skip_host_subs, skip_url_subs, skip_seed_hosts):
    p = _safe_urlparse(url)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return None, None, "drop_invalid"
    low_url = url.lower().split("#")[0]
    if p.path.lower().endswith(_NON_PAGE_EXTS):
        return None, None, "drop_invalid"
    if any(sub in low_url for sub in skip_url_subs):
        return None, None, "drop_skip_url"
    host = p.netloc.lower().removeprefix("www.")
    if any(host == d or host.endswith("." + d) for d in skip_domains):
        return None, None, "drop_skip_domain"
    if any(sub in host for sub in skip_host_subs):
        return None, None, "drop_skip_sub"
    if host in skip_seed_hosts:
        return None, None, "drop_seed"
    etsy = _ETSY_SHOP_RE.search(url)
    if etsy:
        slug = etsy.group(1)
        return f"etsy.com/shop/{slug.lower()}", f"https://www.etsy.com/shop/{slug}", ""
    return host, f"https://{host}/", ""


def label(d, is_flat_lay=False):
    h_face = float(THR.get("human_face", 0.60))
    h_hand = float(THR.get("human_hand", 0.50))
    h_person = float(THR.get("human_person", 0.60))
    h_skin = float(THR.get("human_skin_min", 0.0))
    hand_strong = float(THR.get("hand_strong", 0.70))
    hand_skin_min = float(THR.get("hand_skin_min", 0.25))
    face_strong = float(THR.get("face_strong", 0.65))
    face_skin_min = float(THR.get("face_skin_min", 0.08))

    if (
        (d["face"] > h_face and d["hand"] > h_hand and d["person"] > h_person and d["skin_ratio"] >= h_skin)
        or (d["hand"] >= hand_strong and d["skin_ratio"] >= hand_skin_min)
        or (d["face"] >= face_strong and d["skin_ratio"] >= face_skin_min)
    ):
        return "skip-human"
    if d["mannequin_likely"]:
        return "sexy-mannequin"
    if is_flat_lay:
        if (
            d["face"] <= float(THR.get("flat_lay_max_face", 0.35))
            and d["hand"] <= float(THR.get("flat_lay_max_hand", 0.30))
            and d["person"] <= float(THR.get("flat_lay_max_person", 0.45))
        ):
            return "sexy-flatlay"
        return "skip-unclear"
    if (
        d["person"] > float(THR.get("mannequin_person_min", 0.40))
        and d["face"] <= float(THR.get("soft_face_max", 0.25))
        and d["hand"] <= float(THR.get("soft_hand_max", 0.30))
    ):
        return "sexy-person"
    return "skip-unclear"


def _is_image_ct(headers):
    ct = (headers.get("Content-Type") or "").lower().split(";")[0].strip()
    return (not ct) or ct.startswith("image/")


def _write_queue(path, rows, stats):
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    tmp_path = f"{path}.tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
        f.write(json.dumps({"summary": True, "hosts": len(rows), "stats": stats, "ts": int(time.time())}) + "\n")
    os.replace(tmp_path, path)


def run(minutes=None, skip_domains=None, seen_hosts=None):
    from detect import detect

    if minutes is None:
        minutes = float(os.environ.get("IMAGE_QUEUE_MINUTES") or os.environ.get("MINUTES") or IQ.get("minutes", 10))
    start_ts = time.time()
    run_s = max(30.0, float(minutes) * 60.0)
    margin = min(float(RUN.get("deadline_margin_seconds", 25)), run_s * 0.1)
    deadline = start_ts + run_s - margin

    queries = list(IQ.get("queries", []))
    engines = [e.strip().lower() for e in IQ.get("engines", ["bing_images"]) if e.strip()]
    pages_per_query = max(1, int(IQ.get("pages_per_query", 2)))
    per_page = max(5, int(IQ.get("results_per_page", 35)))
    thumb_delay = float(IQ.get("delay_seconds", 0.35))
    query_delay = float(IQ.get("query_delay_seconds", 1.5))
    thumb_timeout = int(IQ.get("thumb_timeout_seconds", 10))
    max_img_bytes = int(RUN.get("max_image_bytes", 2_000_000))
    min_dim = int(THR.get("min_thumb_dim", RUN.get("min_image_dim", 32)))
    max_thumbs_host = int(IQ.get("max_thumbs_per_host", 4))
    max_human_host = int(IQ.get("max_human_per_host", 2))
    max_total_thumbs = int(IQ.get("max_total_thumbs", 450))
    max_hosts = int(IQ.get("max_hosts", 120))
    max_c_qerr = int(IQ.get("max_consecutive_query_errors", 4))
    max_c_terr = int(IQ.get("max_consecutive_thumb_errors", 15))
    progress_every = int(RUN.get("progress_every_seconds", 60))
    flat_lay_kws = tuple(k.lower() for k in IQ.get("flat_lay_keywords", ["flat lay", "flat-lay", "flatlay"]))

    w_man = int(THR.get("weight_mannequin", 3))
    w_flat = int(THR.get("weight_flatlay", 2))
    w_pers = int(THR.get("weight_person", 1))
    w_hum = int(THR.get("weight_human", 4))

    skip_doms = set(d.lower() for d in DISC.get("skip_domains", [])) | set(d.lower() for d in IQ.get("skip_domains", []))
    if skip_domains:
        skip_doms |= {d.lower().removeprefix("www.") for d in skip_domains}
    skip_hsubs = tuple(s.lower() for s in list(DISC.get("skip_host_substrings", [])) + list(IQ.get("skip_host_substrings", [])))
    skip_usubs = tuple(s.lower() for s in IQ.get("skip_url_substrings", ["etsy.com/listing"]))
    skip_seeds = _seed_hosts() if DISC.get("skip_seed_stores", True) else set()
    seen_hashes = _load_seen(SEEN_FILE)
    seen_hosts_norm = {h.lower().removeprefix("www.") for h in (seen_hosts or ())}

    stats = {
        "queries": 0, "items": 0, "thumbs": 0, "sexy_hosts": 0,
        "sexy_mannequin": 0, "sexy_flatlay": 0, "sexy_person": 0,
        "skip_human": 0, "skip_unclear": 0, "skipped_seen": 0,
        "drop_skip_domain": 0, "drop_skip_sub": 0, "drop_skip_url": 0, "drop_seed": 0, "drop_invalid": 0,
        "query_err": 0, "thumb_err": 0, "detector_dead": 0,
    }
    seen_pages, seen_thumbs, host_map = set(), set(), {}
    c_qerr = c_terr = 0
    detector_dead = False
    last_progress = start_ts

    _log(
        f"[imgq] start min={round(run_s / 60, 1)} queries={len(queries)} pages={pages_per_query} "
        f"engines={','.join(engines)} seen={len(seen_hashes)} salt={'on' if DEDUP_SALT else 'off'}"
    )
    if "bing_images" not in engines:
        _log(f"[imgq] belum ada engine terdukung di {engines}; selesai")
        return [], stats

    for q_idx, q in enumerate(queries, 1):
        if time.time() >= deadline or detector_dead or stats["thumbs"] >= max_total_thumbs:
            break
        if c_qerr >= max_c_qerr:
            _log(f"[imgq] circuit-breaker aktif setelah {c_qerr} query gagal beruntun")
            break
        is_flat = any(kw in q.lower() for kw in flat_lay_kws)
        for page in range(pages_per_query):
            if time.time() >= deadline or detector_dead or stats["thumbs"] >= max_total_thumbs:
                break
            _sleep_until(query_delay if stats["queries"] > 0 else 0, deadline)
            if time.time() >= deadline:
                break
            stats["queries"] += 1
            try:
                items = bing_images(q, page=page, count=per_page, deadline=deadline)
            except Exception as e:
                stats["query_err"] += 1
                c_qerr += 1
                _log(f"[imgq] query {q_idx}/{len(queries)} p{page + 1} gagal ({type(e).__name__})")
                if c_qerr >= max_c_qerr:
                    break
                continue
            if not items:
                c_qerr += 1
                _log(f"[imgq] query {q_idx}/{len(queries)} p{page + 1} kosong")
                continue
            c_qerr = 0
            stats["items"] += len(items)

            for it in items:
                if time.time() >= deadline or detector_dead or stats["thumbs"] >= max_total_thumbs:
                    break
                purl, turl = it["source_page_url"], it["thumb_url"]
                if purl in seen_pages or turl in seen_thumbs:
                    continue
                key, target_url, drop_rsn = _normalize_candidate(purl, skip_doms, skip_hsubs, skip_usubs, skip_seeds)
                if not key:
                    stats[drop_rsn] += 1
                    continue
                kh = _hash_key(key)
                if key in seen_hosts_norm or kh in seen_hashes:
                    stats["skipped_seen"] += 1
                    continue
                rec = host_map.get(key)
                if rec and (rec["checked"] >= max_thumbs_host or rec["hits_human"] >= max_human_host):
                    continue
                seen_pages.add(purl)
                seen_thumbs.add(turl)

                _sleep_until(thumb_delay, deadline)
                if time.time() >= deadline:
                    break
                try:
                    st, _, raw, accepted = _http_read(
                        turl, thumb_timeout, max_img_bytes, deadline,
                        "image/avif,image/webp,image/apng,image/*,*/*;q=0.8",
                        accept_check=_is_image_ct,
                    )
                    if st != 200 or not accepted or not raw:
                        stats["thumb_err"] += 1
                        c_terr += 1
                        continue
                    d = detect(raw, min_dim=min_dim)
                except Exception as e:
                    if "detektor nonaktif" in str(e).lower():
                        detector_dead = True
                        stats["detector_dead"] = 1
                        _log("[imgq] detektor ONNX nonaktif; hentikan triage thumbnail")
                        break
                    stats["thumb_err"] += 1
                    c_terr += 1
                    if c_terr >= max_c_terr:
                        _log(f"[imgq] terlalu banyak error thumbnail beruntun ({c_terr}); berhenti")
                        detector_dead = True
                        break
                    continue

                c_terr = 0
                stats["thumbs"] += 1
                lab = label(d, is_flat_lay=is_flat)
                if rec is None:
                    rec = {
                        "key": key, "key_hash": kh, "target_url": target_url,
                        "sample_pages": [], "checked": 0,
                        "hits_mannequin": 0, "hits_flatlay": 0, "hits_person": 0,
                        "hits_human": 0, "hits_unclear": 0,
                        "queries": set(), "best_label": "", "best_rank": 0,
                        "best_detected": d, "ts": int(time.time()),
                    }
                    host_map[key] = rec
                rec["checked"] += 1
                rec["queries"].add(q_idx)
                if lab.startswith("sexy-") and len(rec["sample_pages"]) < 3 and purl not in rec["sample_pages"]:
                    rec["sample_pages"].append(purl)
                rank_map = {"sexy-mannequin": 3, "sexy-flatlay": 2, "sexy-person": 1}
                if lab == "sexy-mannequin":
                    rec["hits_mannequin"] += 1; stats["sexy_mannequin"] += 1
                elif lab == "sexy-flatlay":
                    rec["hits_flatlay"] += 1; stats["sexy_flatlay"] += 1
                elif lab == "sexy-person":
                    rec["hits_person"] += 1; stats["sexy_person"] += 1
                elif lab == "skip-human":
                    rec["hits_human"] += 1; stats["skip_human"] += 1
                else:
                    rec["hits_unclear"] += 1; stats["skip_unclear"] += 1
                if rank_map.get(lab, 0) > rec["best_rank"]:
                    rec["best_rank"] = rank_map[lab]
                    rec["best_label"] = lab
                    rec["best_detected"] = d

            if time.time() - last_progress >= progress_every:
                last_progress = time.time()
                _log(
                    f"[imgq] t={int(last_progress - start_ts)}s q={stats['queries']} "
                    f"th={stats['thumbs']} man={stats['sexy_mannequin']} flat={stats['sexy_flatlay']} "
                    f"pers={stats['sexy_person']} hum={stats['skip_human']} unc={stats['skip_unclear']} "
                    f"hosts={len(host_map)} err={stats['query_err']}/{stats['thumb_err']}"
                )

    rows = []
    for rec in host_map.values():
        hits_sexy = rec["hits_mannequin"] + rec["hits_flatlay"] + rec["hits_person"]
        q_score = (
            rec["hits_mannequin"] * w_man
            + rec["hits_flatlay"] * w_flat
            + rec["hits_person"] * w_pers
            - rec["hits_human"] * w_hum
        )
        if hits_sexy <= 0 or q_score <= 0:
            continue
        rows.append({
            "key": rec["key"],
            "key_hash": rec["key_hash"],
            "target_url": rec["target_url"],
            "sample_pages": rec["sample_pages"],
            "queue_score": q_score,
            "hits_total": rec["checked"],
            "hits_mannequin": rec["hits_mannequin"],
            "hits_flatlay": rec["hits_flatlay"],
            "hits_person": rec["hits_person"],
            "hits_human": rec["hits_human"],
            "hits_unclear": rec["hits_unclear"],
            "queries_count": len(rec["queries"]),
            "best_label": rec["best_label"],
            "best_detected": rec["best_detected"],
            "ts": rec["ts"],
        })

    rows.sort(key=lambda r: (-r["queue_score"], -r["hits_mannequin"], -(r["hits_flatlay"] + r["hits_person"]), -r["hits_total"]))
    rows = rows[:max_hosts]
    stats["sexy_hosts"] = len(rows)
    _log(f"[imgq] done hosts={len(rows)} stats={json.dumps(stats)}")
    return rows, stats


if __name__ == "__main__":
    rows, stats = run()
    _write_queue(OUTPUT_FILE, rows, stats)
           
