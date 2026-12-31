"""Uji ground truth: 16 SKIP manusia vs toko flat-lay PASS."""
import json, time, urllib.request
from dom import parse
from detect import detect

UA = "CatalogIndex/1.0 (polite catalog indexer)"
HUMAN = ["refined-consign.com","thewornstore.com","sofiadesignerconsignment.com",
 "sabrinascloset.com","thereluxe.com","daisyandstella.com","estelleamore.com",
 "rubabshijab.com","thedressoutlet.com","thefashionvault.com","nourmodesty.com",
 "miskandsilkboutique.com","libertazleathers.com","leatherbound.ink",
 "abayasboutique.com","themodestcollective.com"]
CLEAN = ["www.amarcordvintagefashion.com","deargolden.com","resurrectionvintage.com",
 "vintagedresscloset.com"]

def get(url):
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as r:
        return r.read(2_000_000)

def check(host):
    try:
        body = get(f"https://{host}/").decode(errors="ignore")
    except Exception as e:
        return {"store": host, "error": type(e).__name__}
    imgs = [i["src"] for i in parse(f"https://{host}/", body).images
            if i["src"].startswith("http") and not i["src"].endswith((".svg", ".gif"))][:8]
    best = {"face": 0, "hand": 0, "person": 0, "skin_ratio": 0, "mannequin_likely": False}
    n = 0
    for src in imgs:
        try:
            d = detect(get(src)); n += 1
            for k in ("face","hand","person","skin_ratio"): best[k] = max(best[k], d[k])
            best["mannequin_likely"] = best["mannequin_likely"] or d["mannequin_likely"]
        except Exception:
            pass
        time.sleep(0.5)
    return {"store": host, "images": n, "best": best}

for label, hosts in (("HUMAN", HUMAN), ("CLEAN", CLEAN)):
    for h in hosts:
        print(label, json.dumps(check(h)), flush=True)
