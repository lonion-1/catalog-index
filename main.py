#!/usr/bin/env python3
"""Polite catalog index crawler. Stdlib only, robots-respecting, low rate."""
import html, json, os, re, sys, time, tomllib
import urllib.request, urllib.robotparser, urllib.error
from urllib.parse import urlparse, urljoin, quote_plus, unquote
from dom import parse, products_from_jsonld, sitemap_urls
from detect import detect

UA = "CatalogIndex/1.0 (polite catalog indexer)"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _cfg_file:
    CFG = tomllib.load(_cfg_file)
RUN, FILT, DISC = CFG["run"], CFG["filter"], CFG["discovery"]
DEADLINE = time.time() + int(os.environ.get("MINUTES", RUN["minutes"])) * 60
MAX_STORES = int(os.environ.get("MAX_STORES", RUN["max_stores"]))
OUT = open(os.environ.get("OUT", "out.jsonl"), "a", encoding="utf-8")
_robots = {}

STATS = {"discovered": 0, "analyzed": 0, "fetch_ok": 0, "fetch_blocked": 0}

def _allowed(url):
    # Cek izin robots.txt per host dengan cache agar hemat request
    host = urlparse(url).netloc
    if host not in _robots:
        rp = urllib.robotparser.RobotFileParser()
        rp.set_url(f"{urlparse(url).scheme}://{host}/robots.txt")
        try: rp.read()
        except Exception: rp = None
        _robots[host] = rp
    rp = _robots[host]
    if rp is not None and not rp.can_fetch(UA, url):
        STATS["fetch_blocked"] += 1
        return False
    return True

def fetch(url):
    if time.time() > DEADLINE:
        return None, ""
    if not _allowed(url):
        return None, "robots"
    time.sleep(RUN["delay_seconds"])
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "en"})
    try:
        with urllib.request.urlopen(req, timeout=RUN["timeout_seconds"]) as r:
            STATS["fetch_ok"] += 1
            if "html" not in r.headers.get("Content-Type", "html"):
                return r.status, ""
            return r.status, r.read(600_000).decode(errors="ignore")
    except Exception as e:
        code = getattr(e, "code", None)
        if code in (403, 429):
            STATS["fetch_blocked"] += 1
        return code, type(e).__name__

def fetch_image(url):
    # Unduh gambar dengan mematuhi batas waktu, robots.txt, delay, dan timeout config
    if time.time() > DEADLINE:
        return None
    if not _allowed(url):
        return None
    time.sleep(RUN["image_delay_seconds"])
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    try:
        with urllib.request.urlopen(req, timeout=RUN["timeout_seconds"]) as r:
            STATS["fetch_ok"] += 1
            return r.read(RUN["max_image_bytes"])
    except Exception as e:
        if getattr(e, "code", None) in (403, 429):
            STATS["fetch_blocked"] += 1
        return None

def links(base, body):
    out = []
    for m in re.finditer(r'href=["\']([^"\']+)["\']', body, re.I):
        u = urljoin(base, html.unescape(m.group(1)))
        if u.startswith("http"):
            out.append(u.split("#")[0])
    return out

def seed_links():
    keywords = tuple(k.lower() for k in CFG["seeds"]["seed_keywords"])
    for seed in CFG.get("seeds", {}).get("stores", []):
        status, body = fetch(seed)
        if status != 200 or not body:
            continue
        for link in parse(seed, body).links:
            u, ctx = link["url"], (link["text"] + " " + link["url"]).lower()
            host = urlparse(u).netloc.lower().removeprefix("www.")
            if host and host != urlparse(seed).netloc.lower().removeprefix("www.") and \
               any(k in ctx for k in keywords):
                yield u

def discover():
    seen = set()
    for q in DISC["queries"]:
        for page in range(RUN["pages_per_query"]):
            if time.time() > DEADLINE:
                return
            found = list(seed_links()) if page == 0 and q == DISC["queries"][0] else []
            for tpl in CFG.get("seeds", {}).get("engines", []):
                url = tpl.format(q=quote_plus(q), p=page, p20=page*20+1, p30=page*30)
                status, body = fetch(url)
                if not body or status != 200:
                    continue
                found += [unquote(x) for x in re.findall(r'uddg=([^&"]+)', body)]
                found += re.findall(r'<link>(https?://[^<]+)</link>', body)
                found += links(url, body)
            for u in found:
                host = urlparse(u).netloc.lower().removeprefix("www.")
                if any(host == d or host.endswith("." + d) for d in DISC["skip_domains"]):
                    continue
                if any(x in host for x in ("bing.", "microsoft", "shopify", "hcaptcha",
                        "judge.me", "google", "gstatic", "cloudflare", "cdn.", "apps.",
                        "api.", "shop.app", "duckduckgo", "brave.com", "yandex")):
                    continue
                key = u if "etsy.com/shop/" in u else host
                if key in seen:
                    continue
                seen.add(key)
                STATS["discovered"] += 1
                yield u if "etsy.com/shop/" in u else f"https://{host}/"

PRICE = re.compile(r'(?:\$|USD|€|£)\s?([\d,]+(?:\.\d{2})?)|Rp\s?([\d.]{6,})', re.I)
EMAIL = re.compile(r'[\w.+-]+@[\w-]+\.[\w.]+')
IG = re.compile(r'instagram\.com/([\w.]+)|@([\w.]{3,30})\s+(?:on\s+)?(?:instagram|ig)\b', re.I)

def analyze(start):
    pages, queue, visited = [], [start], set()
    prices, emails, igs = [], set(), set()
    mannequin = human = 0
    detected = {"face": 0, "hand": 0, "person": 0, "skin_ratio": 0, "mannequin_likely": False}
    img_checked = 0
    catalog_urls, product_urls = [], []
    while queue and len(pages) < RUN["max_pages_per_store"] and time.time() <= DEADLINE:
        url = queue.pop(0)
        if url in visited:
            continue
        visited.add(url)
        status, body = fetch(url)
        if status != 200 or not body:
            continue
        pages.append(url)
        dom = parse(url, body)
        if len(pages) == 1:
            for im in dom.images[:RUN["max_images_per_store"]]:
                src = im["src"]
                if not src.startswith("http") or src.lower().endswith((".svg", ".gif")):
                    continue
                try:
                    data = fetch_image(src)
                    if not data:
                        continue
                    d = detect(data)
                    img_checked += 1
                    for k in ("face", "hand", "person", "skin_ratio"):
                        detected[k] = max(detected[k], d[k])
                    detected["mannequin_likely"] = detected["mannequin_likely"] or d["mannequin_likely"]
                except Exception:
                    pass
        alt = " ".join(i["alt"].lower() for i in dom.images)
        human += sum(alt.count(k) for k in
            ("model wearing", "woman wearing", "worn by", "lookbook", "runway", "editorial"))
        text = " ".join(dom.text)
        for p in products_from_jsonld(dom.jsonld):
            try: prices.append(float(p["price"]))
            except (TypeError, ValueError): pass
            if p["url"] and p["url"] not in product_urls: product_urls.append(p["url"])
        for m in PRICE.finditer(text):
            v = m.group(1) or m.group(2)
            try:
                n = float(v.replace(",", "").replace(".", "") if m.group(2) else v.replace(",", ""))
                prices.append(round(n / FILT["idr_to_usd_rate"], 2) if m.group(2) else n)
            except ValueError:
                pass
        emails.update(e.lower() for e in EMAIL.findall(text)
                      if not e.lower().endswith((".png", ".jpg", ".gif", ".webp")))
        for m in IG.finditer(body):
            h = (m.group(1) or m.group(2) or "").strip(".")
            if h and h.lower() not in ("p", "reel", "explore", "accounts"):
                igs.add("@" + h)
        low = body.lower()
        mannequin += sum(low.count(k) for k in ("mannequin", "dress form", "dress-form", "flat lay", "flat-lay", "ghost mannequin"))
        human += sum(low.count(k) for k in ("model wears", "on model", "model is wearing", "worn by"))
        for u in [l["url"] for l in dom.links]:
            if urlparse(u).netloc != urlparse(start).netloc:
                continue
            lu = u.lower()
            if any(x in lu for x in (".css", ".js", ".png", ".jpg", ".svg", "${", "/cdn/")):
                continue
            if "/products/" in lu or "/product/" in lu or "/listing/" in lu:
                if u not in product_urls: product_urls.append(u)
            elif any(k in lu for k in ("dress", "collection", "shop", "catalog", "contact")):
                if u not in catalog_urls: catalog_urls.append(u)
                if u not in visited and len(queue) < 3:
                    queue.append(u)
    if not pages:
        return None
    origin = f"{urlparse(start).scheme}://{urlparse(start).netloc}"
    status, body = fetch(origin + "/products.json?limit=50")
    if status == 200 and body:
        try:
            for p in json.loads(body).get("products", []):
                product_urls.append(f"{origin}/products/{p.get('handle','')}")
                for v in p.get("variants", []):
                    try: prices.append(float(v["price"]))
                    except (TypeError, ValueError, KeyError): pass
        except Exception: pass
    status, body = fetch(origin + "/sitemap.xml")
    if status == 200 and body:
        for u in sitemap_urls(body):
            if "/products/" in u and u not in product_urls:
                product_urls.append(u)
    prices = sorted(p for p in prices if 5 <= p <= 100000)
    above = [p for p in prices if p >= FILT["min_price_majority"]]
    band = [p for p in prices if FILT["price_band_low"] <= p <= FILT["price_band_high"]]
    score = 0
    score += 3 if prices and len(above) / len(prices) >= 0.5 else 0
    score += 2 if band else 0
    score += 2 if emails or igs else 0
    score += 2 if mannequin > 0 else 0
    score -= 3 if human > 2 else 0
    # kalibrasi 31 Des: manekin terbaca person; hukum berat hanya face+hand+person tinggi
    if detected["mannequin_likely"]:
        pass  # person tinggi tanpa face/hand = manekin, jangan dihukum
    elif detected["face"] > 0.6 and detected["hand"] > 0.5 and detected["person"] > 0.6 and detected["skin_ratio"] > 0.05:
        score -= 6
    elif max(detected["face"], detected["person"]) > 0.4:
        score -= 2
    score += 1 if product_urls else 0
    return {
        "store": urlparse(start).netloc, "start_url": start, "pages": pages,
        "catalog_urls": catalog_urls[:8], "product_urls": product_urls[:12],
        "price_count": len(prices),
        "price_min": prices[0] if prices else None,
        "price_max": prices[-1] if prices else None,
        "pct_above_150": round(len(above) / len(prices), 2) if prices else 0,
        "band_200_700_count": len(band),
        "emails": sorted(emails)[:5], "instagram": sorted(igs)[:5],
        "mannequin_signals": mannequin, "human_signals": human,
        "detected": detected, "images_checked": img_checked,
        "score": score, "ts": int(time.time()),
    }

def main():
    n = 0
    try:
        for start in discover():
            if n >= MAX_STORES or time.time() > DEADLINE:
                break
            row = analyze(start)
            if row:
                OUT.write(json.dumps(row, ensure_ascii=False) + "\n"); OUT.flush()
                n += 1
    finally:
        # Pastikan ringkasan & file output tetap tertutup rapi walau ada exception
        STATS["analyzed"] = n
        print(json.dumps({"stats": STATS}), flush=True)
        OUT.write(json.dumps({"summary": True, "stores": n, "stats": STATS, "ts": int(time.time())}) + "\n")
        OUT.close()

if __name__ == "__main__":
    main()
