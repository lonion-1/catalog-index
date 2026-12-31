"""Image-search discovery: thumbnail dulu, detektor di pintu depan.
Query -> Bing Images (murl/turl/purl) -> unduh thumbnail -> ONNX ->
sexy (antre analisis) vs skip. Jalur lama tidak disentuh."""
import html, json, re, time, urllib.parse, urllib.request

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/134 Safari/537.36"}
QUERIES = ["vintage evening dress mannequin", "vintage dress dress form boutique",
           "designer consignment dress mannequin shop", "ghost mannequin evening dress",
           "modest luxury abaya flat lay boutique", "leather wallet flat lay handmade boutique"]

def bing_images(query, count=35):
    url = "https://www.bing.com/images/async?q=" + urllib.parse.quote(query) + f"&count={count}first=0&count={count}"
    body = urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=20).read().decode("utf8", "ignore")
    out = []
    for m in re.finditer(r'\{&quot;murl&quot;:&quot;(.*?)&quot;.*?&quot;turl&quot;:&quot;(.*?)&quot;.*?&quot;purl&quot;:&quot;(.*?)&quot;.*?&quot;t&quot;:&quot;(.*?)&quot;', body):
        out.append({"image_url": html.unescape(m.group(1)), "thumb_url": html.unescape(m.group(2)),
                    "source_page_url": html.unescape(m.group(3)), "title": html.unescape(m.group(4))[:160]})
    if not out:  # varian JSON polos
        for m in re.finditer(r'"murl":"(.*?)".*?"turl":"(.*?)".*?"purl":"(.*?)".*?"t":"(.*?)"', body):
            out.append({"image_url": m.group(1), "thumb_url": m.group(2),
                        "source_page_url": m.group(3), "title": m.group(4)[:160]})
    return out

def label(d):
    if (d["face"] > 0.6 and d["hand"] > 0.5 and d["person"] > 0.6) or (d["hand"] >= 0.7 and d["skin_ratio"] >= 0.25) or (d["face"] >= 0.65 and d["skin_ratio"] >= 0.08):
        return "skip-human"
    if d["mannequin_likely"] or d["person"] > 0.4:
        return "sexy"
    return "skip-unclear"

def run(minutes=15, skip_domains=(), seen_hosts=()):
    from detect import detect
    deadline = time.time() + minutes * 60
    queue, stats = [], {"queries": 0, "thumbs": 0, "sexy": 0, "skip": 0, "err": 0}
    seen_url = set()
    for q in QUERIES:
        if time.time() >= deadline: break
        stats["queries"] += 1
        try: items = bing_images(q)
        except Exception: stats["err"] += 1; continue
        for it in items:
            if time.time() >= deadline: break
            host = urllib.parse.urlparse(it["source_page_url"]).netloc.lower()
            if host in seen_hosts or any(s in host for s in skip_domains) or it["source_page_url"] in seen_url:
                continue
            seen_url.add(it["source_page_url"])
            try:
                data = urllib.request.urlopen(urllib.request.Request(it["thumb_url"], headers=UA), timeout=12).read()
                d = detect(data)
            except Exception:
                stats["err"] += 1; continue
            stats["thumbs"] += 1
            lab = label(d)
            if lab == "sexy":
                stats["sexy"] += 1
                queue.append({**it, "host": host, "detected": d, "label": lab, "query": q})
            else:
                stats["skip"] += 1
            time.sleep(0.3)
    return queue, stats

if __name__ == "__main__":
    import os
    q, s = run(minutes=float(os.environ.get("MINUTES", "15")))
    with open("queue.jsonl", "w") as f:
        for r in q: f.write(json.dumps(r) + "\n")
        f.write(json.dumps({"summary": True, "stats": s}) + "\n")
    print(s)
