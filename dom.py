"""DOM parser stdlib: tautan+teks, gambar alt, JSON-LD, meta. Keluar data bersih."""
import html, json, re
from html.parser import HTMLParser
from urllib.parse import urljoin

def _pick_srcset(srcset_val):
    # Pilih gambar dengan lebar sekitar 600-1200px agar cocok untuk model 640x640
    if not srcset_val:
        return ""
    candidates = []
    for m in re.finditer(r'(\S+)\s+(\d+)([wx])', srcset_val):
        u = m.group(1).strip().lstrip(",")
        num, unit = int(m.group(2)), m.group(3)
        score = num if unit == "w" else num * 400
        candidates.append((score, u))
    if not candidates:
        return srcset_val.split(",")[0].strip().split()[0]
    candidates.sort(key=lambda item: (0 if 600 <= item[0] <= 1200 else 1, abs(item[0] - 800)))
    return candidates[0][1]

class DOM(HTMLParser):
    def __init__(self, base):
        super().__init__(convert_charrefs=True)
        self.base, self.links, self.images, self.meta = base, [], [], {}
        self.jsonld, self.text, self._a, self._script = [], [], None, None
        self._skip_text = 0
        self._in_picture = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a" and a.get("href"):
            self._a = [urljoin(self.base, a["href"]), ""]
        elif tag == "img":
            # Prioritas: src asli (bukan data URI) -> data-src -> srcset / data-srcset
            raw_src = (a.get("src") or "").strip()
            if not raw_src or raw_src.lower().startswith("data:"):
                raw_src = (a.get("data-src") or "").strip()
            if not raw_src or raw_src.lower().startswith("data:"):
                raw_src = _pick_srcset(a.get("data-srcset") or a.get("srcset") or "")
            self.images.append({
                "src": urljoin(self.base, raw_src) if raw_src else "",
                "alt": a.get("alt") or "",
            })
        elif tag == "meta" and (a.get("property") or "").startswith("og:"):
            self.meta[a["property"][3:]] = a.get("content", "")
        elif tag == "script":
            stype = (a.get("type") or "").strip().lower()
            if stype.startswith("application/ld+json"):
                self._script = ""
            else:
                self._skip_text += 1
        elif tag == "style":
            self._skip_text += 1
        elif tag == "picture":
            self._in_picture += 1
        elif tag == "source" and self._in_picture:
            stype = (a.get("type") or "").strip().lower()
            if not stype or stype.startswith("image/"):
                s_src = _pick_srcset(a.get("data-srcset") or a.get("srcset") or a.get("src") or "")
                if s_src and not s_src.lower().startswith("data:"):
                    self.images.append({"src": urljoin(self.base, s_src), "alt": ""})
        style = a.get("style") or ""
        if "url(" in style.lower():
            for m in re.finditer(r'background(?:-image)?\s*:[^;]*url\(\s*["\']?([^"\')]+)["\']?\s*\)', style, re.I):
                bg = m.group(1).strip()
                if bg and not bg.lower().startswith("data:"):
                    self.images.append({"src": urljoin(self.base, bg), "alt": "hero-bg"})

    def handle_data(self, d):
        if self._script is not None:
            self._script += d
        elif self._skip_text == 0 and d.strip():
            self.text.append(d.strip())
            if self._a is not None:
                self._a[1] += d.strip() + " "

    def handle_endtag(self, tag):
        if tag == "a" and self._a:
            self.links.append({
                "url": self._a[0].split("#")[0],
                "text": self._a[1].strip()[:120],
            })
            self._a = None
        elif tag == "script":
            if self._script is not None:
                try:
                    self.jsonld.append(json.loads(self._script))
                except Exception:
                    pass
                self._script = None
            elif self._skip_text > 0:
                self._skip_text -= 1
        elif tag == "style" and self._skip_text > 0:
            self._skip_text -= 1
        elif tag == "picture" and self._in_picture > 0:
            self._in_picture -= 1

def parse(base, body):
    d = DOM(base)
    try:
        d.feed(body)
    except Exception:
        pass
    return d

def products_from_jsonld(nodes):
    out = []
    def walk(n):
        if isinstance(n, dict):
            t = n.get("@type")
            is_product = (
                t in ("Product", "ProductGroup")
                or (isinstance(t, list) and any(x in ("Product", "ProductGroup") for x in t))
            )
            if is_product:
                offers = n.get("offers") or {}
                if isinstance(offers, list):
                    offers = offers[0] if offers else {}
                out.append({
                    "name": str(n.get("name", ""))[:160],
                    "price": offers.get("price") or offers.get("lowPrice") or offers.get("highPrice"),
                    "currency": offers.get("priceCurrency"),
                    "availability": str(offers.get("availability", "")).split("/")[-1],
                    "url": n.get("url", ""),
                })
            for v in n.values():
                walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    walk(nodes)
    return out

def sitemap_urls(body):
    raw = re.findall(r"<loc>\s*(?:<!\[CDATA\[)?(https?://[^<\]]+?)(?:\]\]>)?\s*</loc>", body, re.I)
    return [html.unescape(u.strip()) for u in raw]
