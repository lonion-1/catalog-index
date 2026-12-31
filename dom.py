"""DOM parser stdlib: tautan+teks, gambar alt, JSON-LD, meta. Keluar data bersih."""
import json, re
from html.parser import HTMLParser
from urllib.parse import urljoin

class DOM(HTMLParser):
    def __init__(self, base):
        super().__init__(convert_charrefs=True)
        self.base, self.links, self.images, self.meta = base, [], [], {}
        self.jsonld, self.text, self._a, self._script = [], [], None, None
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a" and a.get("href"):
            self._a = [urljoin(self.base, a["href"]), ""]
        elif tag == "img":
            # Prioritaskan src asli; abaikan placeholder data URI agar jatuh ke data-src
            raw_src = (a.get("src") or "").strip()
            if not raw_src or raw_src.lower().startswith("data:"):
                raw_src = (a.get("data-src") or "").strip()
            self.images.append({"src": urljoin(self.base, raw_src) if raw_src else "",
                                "alt": a.get("alt") or ""})
        elif tag == "meta" and a.get("property", "").startswith("og:"):
            self.meta[a["property"][3:]] = a.get("content", "")
        elif tag == "script" and (a.get("type") or "").strip().lower().startswith("application/ld+json"):
            self._script = ""
    def handle_data(self, d):
        if self._script is not None:
            self._script += d
        elif d.strip():
            self.text.append(d.strip())
            if self._a is not None:
                self._a[1] += d.strip() + " "
    def handle_endtag(self, tag):
        if tag == "a" and self._a:
            self.links.append({"url": self._a[0].split("#")[0],
                               "text": self._a[1].strip()[:120]})
            self._a = None
        elif tag == "script" and self._script is not None:
            try: self.jsonld.append(json.loads(self._script))
            except Exception: pass
            self._script = None

def parse(base, body):
    d = DOM(base)
    try: d.feed(body)
    except Exception: pass
    return d

def products_from_jsonld(nodes):
    out = []
    def walk(n):
        if isinstance(n, dict):
            if n.get("@type") in ("Product", "ProductGroup"):
                offers = n.get("offers") or {}
                if isinstance(offers, list): offers = offers[0] if offers else {}
                out.append({"name": str(n.get("name", ""))[:160],
                            "price": offers.get("price") or offers.get("lowPrice"),
                            "currency": offers.get("priceCurrency"),
                            "availability": str(offers.get("availability", "")).split("/")[-1],
                            "url": n.get("url", "")})
            for v in n.values(): walk(v)
        elif isinstance(n, list):
            for v in n: walk(v)
    walk(nodes)
    return out

def sitemap_urls(body):
    return re.findall(r"<loc>(https?://[^<]+)</loc>", body)
