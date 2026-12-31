#!/usr/bin/env python3
"""Polite catalog index crawler. Stdlib only, robots-respecting, low rate."""
import hashlib, html, json, os, re, sys, time, tomllib
import urllib.request, urllib.robotparser, urllib.error
from collections import Counter
from urllib.parse import urlparse, urljoin, quote_plus, unquote
from dom import parse, products_from_jsonld, sitemap_urls
from detect import detect

UA = "CatalogIndex/1.0 (polite catalog indexer)"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _cfg_file:
    CFG = tomllib.load(_cfg_file)
RUN, FILT, DISC = CFG["run"], CFG["filter"], CFG["discovery"]
SEEDS = CFG.get("seeds", {})
RATES = {k.upper(): float(v) for k, v in CFG.get("currency_rates", {"USD": 1.0}).items()}

DEADLINE = time.time() + int(os.environ.get("MINUTES") or RUN["minutes"]) * 60
MAX_STORES = int(os.environ.get("MAX_STORES") or RUN["max_stores"])
SEEN_FILE = os.environ.get("SEEN_FILE") or RUN["seen_file"]
DEDUP_SALT = os.environ.get("DEDUP_SALT", "")
OUT = open(os.environ.get("OUT", "out.jsonl"), "a", encoding="utf-8")
_robots = {}

STATS = {
    "discovered": 0,
    "skipped_seen": 0,
    "analyzed": 0,
    "fetch_ok": 0,
    "fetch_blocked": 0,
    "fetch_err": 0,
    "img_ok": 0,
    "img_err": 0,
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

def _allowed(url):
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
            with urllib.request.urlopen(req, timeout=RUN["robots_timeout_seconds"]) as r:
                raw = r.read(100_000).decode(errors="ignore")
            rp.parse(raw.splitlines())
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
        STATS["fetch_blocked"] += 1
        return False
    return True

def fetch(url, accept_types=("html", "xhtml", "json", "xml", "rss")):
    if time.time() > DEADLINE:
        return None, ""
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None, "invalid_url"
    if not _allowed(url):
        return None, "robots"
    time.sleep(RUN["delay_seconds"])
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": UA,
            "Accept-Language": "en",
            "Accept": "text/html,application/xhtml+xml,application/xml,application/json;q=0.9,*/*;q=0.8",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=RUN["timeout_seconds"]) as r:
            STATS["fetch_ok"] += 1
            ct = (r.headers.get("Content-Type") or "").lower().split(";")[0].strip()
            if ct and accept_types and not any(t in ct for t in accept_types):
                return r.status, ""
            return r.status, r.read(RUN["max_body_bytes"]).decode(errors="ignore")
    except Exception as e:
        code = getattr(e, "code", None)
        if code in (401, 403, 429):
            STATS["fetch_blocked"] += 1
        else:
            STATS["fetch_err"] += 1
        return code, type(e).__name__

def fetch_image(url):
    # Unduh gambar dengan batas waktu, robots.txt, delay, dan verifikasi Content-Type image/*
    if time.time() > DEADLINE:
        return None
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None
    if not _allowed(url):
        return None
    time.sleep(RUN["image_delay_seconds"])
    req = urllib.request.Request(
        url,
        headers={"User-Agent": UA, "Accept": "image/avif,image/webp,image/apng,image/*,*/*;q=0.8"},
    )
    try:
        with urllib.request.urlopen(req, timeout=RUN["timeout_seconds"]) as r:
            ct = (r.headers.get("Content-Type") or "").lower().split(";")[0].strip()
            if ct and not ct.startswith("image/"):
                return None
            STATS["img_ok"] += 1
            return r.read(RUN["max_image_bytes"])
    except Exception as e:
        if getattr(e, "code", None) in (401, 403, 429):
            STATS["fetch_blocked"] += 1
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

def seed_links():
    keywords = tuple(k.lower() for k in SEEDS.get("seed_keywords", []))
    for seed in SEEDS.get("stores", []):
        if time.time() > DEADLINE:
            return
        status, body = fetch(seed, accept_types=("html", "xhtml"))
        if status != 200 or not body:
            continue
        sp = _safe_urlparse(seed)
        seed_host = sp.netloc.lower().removeprefix("www.") if sp else ""
        for link in parse(seed, body).links:
            u, ctx = link["url"], (link["text"] + " " + link["url"]).lower()
            p = _safe_urlparse(u)
            if not p or p.scheme not in ("http", "https"):
                continue
            host = p.netloc.lower().removeprefix("www.")
            if host and host != seed_host and any(k in ctx for k in keywords):
                yield u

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

def discover(seen_hashes):
    seen_session = set()
    skip_domains = [d.lower() for d in DISC["skip_domains"]]
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()

    def _emit_batch(urls):
        for raw_u in urls:
            key, target_url = _normalize_candidate(raw_u, skip_domains, skip_subs, skip_seed_hosts)
            if not key:
                continue
            kh = _hash_key(key)
            if kh in seen_session:
                continue
            seen_session.add(kh)
            if kh in seen_hashes:
                STATS["skipped_seen"] += 1
                continue
            STATS["discovered"] += 1
            yield kh, target_url

    yield from _emit_batch(seed_links())

    for q in DISC["queries"]:
        for page in range(RUN["pages_per_query"]):
            if time.time() > DEADLINE:
                return
            found = []
            for tpl in SEEDS.get("engines", []):
                if time.time() > DEADLINE:
                    return
                url = tpl.format(q=quote_plus(q), p=page, p20=page * 20 + 1, p30=page * 30)
                status, body = fetch(url, accept_types=("html", "xhtml", "xml", "rss"))
                if not body or status != 200:
                    continue
                found += [unquote(html.unescape(x)) for x in re.findall(r'uddg=([^&"]+)', body)]
                found += [
                    html.unescape(x.strip())
                    for x in re.findall(r'<link>\s*(?:<!\[CDATA\[)?(https?://[^<\]]+?)(?:\]\]>)?\s*</link>', body, re.I)
                ]
                found += links(url, body)
            yield from _emit_batch(found)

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

def analyze(start):
    sp = _safe_urlparse(start)
    if not sp:
        return None
    base_host = sp.netloc.lower().removeprefix("www.")
    origin = f"{sp.scheme}://{sp.netloc}"

    pages, visited = [], set()
    prod_queue, cat_queue, contact_queue = [], [], []
    queued = {start}
    img_seen = set()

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

    while len(pages) < max_pages and time.time() <= DEADLINE:
        url = _next_url()
        if not url:
            break
        if url in visited:
            continue
        visited.add(url)
        status, body = fetch(url, accept_types=("html", "xhtml"))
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
            if img_checked >= RUN["max_images_per_store"] or page_img_checked >= RUN["max_images_per_page"]:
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
            if lp.netloc.lower().removeprefix("www.") != base_host:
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

    status, body = fetch(origin + "/products.json?limit=50", accept_types=("json",))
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

    status, body = fetch(origin + "/sitemap.xml", accept_types=("xml", "rss", "text/plain"))
    if status == 200 and body:
        sm_urls = sitemap_urls(body)
        sub_sitemaps = []
        for u in sm_urls:
            if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                product_urls.append(u)
            elif "sitemap_product" in u.lower() and u.lower().endswith(".xml"):
                sub_sitemaps.append(u)
        if RUN["follow_product_sitemap"] and sub_sitemaps and not any(any(p in x.lower() for p in PRODUCT_PATS) for x in product_urls):
            s2_status, s2_body = fetch(sub_sitemaps[0], accept_types=("xml", "rss", "text/plain"))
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
    try:
        for key_hash, start in discover(seen_hashes):
            if n >= MAX_STORES or time.time() > DEADLINE:
                break
            try:
                row = analyze(start)
            except Exception as e:
                STATS["errors"] += 1
                print(f"[error] gagal menganalisis {start}: {type(e).__name__}: {e}", file=sys.stderr, flush=True)
                continue
            if row:
                OUT.write(json.dumps(row, ensure_ascii=False) + "\n")
                OUT.flush()
                seen_hashes[key_hash] = None
                n += 1
    finally:
        # Simpan state hash deduplikasi, tulis ringkasan, dan tutup file output
        try:
            _save_seen(SEEN_FILE, seen_hashes, RUN["max_seen_entries"])
        except Exception as e:
            print(f"[error] gagal menyimpan state deduplikasi: {type(e).__name__}: {e}", file=sys.stderr, flush=True)
        STATS["analyzed"] = n
        print(json.dumps({"stats": STATS}), flush=True)
        OUT.write(json.dumps({"summary": True, "stores": n, "stats": STATS, "ts": int(time.time())}) + "\n")
        OUT.close()

if __name__ == "__main__":
    main()
    
