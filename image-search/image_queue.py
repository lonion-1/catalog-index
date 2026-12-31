#!/usr/bin/env python3
"""Image-search discovery universal berbasis TOML (tanpa hardcode engine).
Mendukung strategi: attr_json, json_path, regex, regex_chunk, dom_pairs,
rotasi hit-and-run + allow_second_pass, pembeda 200 OK kosong vs ber-hasil,
fallback browser (Obscura -> Playwright), dan agregasi ranking per host."""
import gzip, hashlib, html, io, json, math, os, random, re, shutil, signal
import subprocess, threading, time, tomllib, urllib.error, urllib.request
from collections import deque
from html.parser import HTMLParser
from urllib.parse import parse_qs, quote_plus, unquote, urljoin, urlparse

DEFAULT_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _f:
    CFG = tomllib.load(_f)

RUN = CFG.get("run", {})
HTTP = CFG.get("http", {})
DISC = CFG.get("discovery", {})
SEEDS = CFG.get("seeds", {})
BROW = CFG.get("browser", {})
IQ = CFG.get("image_queue", {})
THR = IQ.get("thresholds", {})

UA_POOL = list(HTTP.get("user_agents") or RUN.get("user_agents") or [DEFAULT_UA])
LANG_POOL = list(HTTP.get("accept_languages") or RUN.get("accept_languages") or ["en-US,en;q=0.9"])
DEDUP_SALT = os.environ.get("DEDUP_SALT", "")
SEEN_FILE = os.environ.get("SEEN_FILE") or RUN.get("seen_file", "state/seen.sha256")
OUTPUT_FILE = os.environ.get("QUEUE_OUT") or IQ.get("output_file", "queue.jsonl")
RESPECT_ENGINE_ROBOTS = bool(RUN.get("respect_robots_for_engines", True))

_NON_PAGE_EXTS = (".jpg", ".jpeg", ".png", ".webp", ".gif", ".svg", ".avif", ".pdf", ".zip")
_ETSY_SHOP_RE = re.compile(r'etsy\.com/shop/([A-Za-z0-9_-]+)', re.I)
_OK_OUTCOMES = ("ok_new", "ok_filtered")
_FALLBACK_OUTCOMES = ("challenge_202", "http_blocked", "captcha_200", "soft_block_200", "empty_200")
_robots = {}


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


def _safe_urlparse(url):
    try:
        return urlparse(url)
    except ValueError:
        return None


def _hash_key(key):
    return hashlib.sha256(f"{DEDUP_SALT}:{key.lower()}".encode("utf-8")).hexdigest()


def _parse_viewports(raw):
    out = []
    for v in raw or []:
        if isinstance(v, dict) and v.get("width") and v.get("height"):
            out.append((int(v["width"]), int(v["height"])))
        elif isinstance(v, (list, tuple)) and len(v) >= 2:
            out.append((int(v[0]), int(v[1])))
    return out or [(1366, 768)]


def _pick_ua_lang():
    return random.choice(UA_POOL), random.choice(LANG_POOL)


def _pick_headers(accept_hdr, extra=None):
    ua, lang = _pick_ua_lang()
    hdrs = {"User-Agent": ua, "Accept-Language": lang, "Accept": accept_hdr}
    if ua.startswith("Mozilla/"):
        hdrs["Upgrade-Insecure-Requests"] = "1"
    if isinstance(extra, dict):
        for k, v in extra.items():
            hdrs[str(k)] = str(v)
    return hdrs


def _sleep_until(seconds, deadline):
    if seconds > 0:
        rem = deadline - time.time()
        if rem > 0:
            time.sleep(min(seconds, rem))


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


def _decode_body(raw_bytes, headers, max_bytes):
    if not raw_bytes:
        return ""
    enc = (headers.get("Content-Encoding") or "").lower().strip() if headers else ""
    if enc == "gzip" or raw_bytes[:2] == b"\x1f\x8b":
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(raw_bytes)) as gz:
                raw_bytes = gz.read(max_bytes + 1)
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


def _http_read(url, timeout, max_bytes, deadline, accept_hdr, accept_check=None,
               extra_headers=None, method="GET", data=None):
    remaining = deadline - time.time()
    if remaining <= 0:
        raise _DeadlineTimeout("deadline tercapai")
    eff_to = max(1, min(math.ceil(timeout), math.ceil(remaining)))
    use_alarm = _use_sigalarm()
    old_handler = None
    req_deadline = time.monotonic() + eff_to + 1.0
    hdrs = _pick_headers(accept_hdr, extra=extra_headers)
    if data is not None and not any(k.lower() == "content-type" for k in hdrs):
        hdrs["Content-Type"] = "application/x-www-form-urlencoded"
    req = urllib.request.Request(url, data=data, headers=hdrs, method=method)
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


def _allowed(url, deadline):
    if not RESPECT_ENGINE_ROBOTS:
        return True
    p = _safe_urlparse(url)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return False
    host = p.netloc.lower()
    if host not in _robots:
        import urllib.robotparser
        rp = urllib.robotparser.RobotFileParser()
        robots_url = f"{p.scheme}://{host}/robots.txt"
        rp.set_url(robots_url)
        try:
            _, hdrs, raw, _ = _http_read(
                robots_url, int(RUN.get("robots_timeout_seconds", 6)), 100_000, deadline, "text/plain,*/*"
            )
            rp.parse(_decode_body(raw, hdrs, 100_000).splitlines())
            _robots[host] = rp
        except urllib.error.HTTPError as e:
            _robots[host] = None if e.code in (404, 410) else "DENY"
        except Exception:
            _robots[host] = "DENY"
    entry = _robots[host]
    return entry is None or (entry != "DENY" and entry.can_fetch("CatalogIndex/1.0", url))


def _kill_proc_group(proc):
    if proc is None:
        return
    try:
        if hasattr(os, "killpg"):
            os.killpg(proc.pid, signal.SIGKILL)
        else:
            proc.kill()
    except (ProcessLookupError, PermissionError, OSError):
        pass


class _BrowserFallback:
    """Fallback ringan khusus image_queue: Obscura (Rust) -> Playwright Chromium."""
    def __init__(self):
        self.obscura_enabled = bool(IQ.get("use_obscura_fallback", RUN.get("use_obscura_fallback", False)))
        self.obscura_bin = (os.environ.get("OBSCURA_BIN") or RUN.get("obscura_bin") or BROW.get("obscura_bin") or "").strip()
        self.obscura_path = None
        self.obscura_ready = None
        self.obscura_stealth_cfg = bool(RUN.get("obscura_stealth", BROW.get("obscura_stealth", True)))
        self.obscura_stealth_ok = False
        self.obscura_timeout = max(4, int(IQ.get("obscura_timeout_seconds", RUN.get("obscura_timeout_seconds", 18))))
        wu = str(RUN.get("obscura_wait_until", "domcontentloaded")).strip().lower()
        self.obscura_wait_until = wu if wu in ("load", "domcontentloaded", "networkidle0") else "domcontentloaded"
        self.obscura_wait_s = max(0, int(RUN.get("obscura_wait_seconds", 2)))
        self.obscura_uses = 0
        self.obscura_max = int(IQ.get("obscura_max_uses", max(10, int(RUN.get("obscura_max_uses_per_run", 60)) // 3)))

        self.pw_enabled = bool(IQ.get("use_playwright_fallback", RUN.get("use_playwright_fallback", False)))
        self.pw_broken = False
        self.pw_uses = 0
        self.pw_max = int(IQ.get("playwright_max_uses", max(5, int(RUN.get("playwright_max_uses_per_run", 20)) // 3)))
        self.pw_timeout = max(5, int(IQ.get("playwright_timeout_seconds", RUN.get("playwright_timeout_seconds", 20))))
        pwu = str(RUN.get("playwright_wait_until", "domcontentloaded")).strip().lower()
        self.pw_wait_until = pwu if pwu in ("load", "domcontentloaded", "networkidle", "commit") else "domcontentloaded"
        self.pw_settle_ms = max(0, int(RUN.get("playwright_settle_ms", 1200)))
        self.pw_cm = None
        self.browser = None
        self.viewports = _parse_viewports(HTTP.get("viewports") or BROW.get("viewports"))
        self.block_resources = set(BROW.get("block_resources") or ["media", "font"]) | {"image"}
        self.max_bytes = int(IQ.get("max_body_bytes", 800_000))

    def enabled(self):
        has_obs = self.obscura_enabled and (self.obscura_ready is not False) and self.obscura_uses < self.obscura_max
        has_pw = self.pw_enabled and not self.pw_broken and self.pw_uses < self.pw_max
        return has_obs or has_pw

    def _init_obscura(self):
        if self.obscura_ready is not None:
            return self.obscura_ready
        exe = self.obscura_bin
        resolved = os.path.abspath(exe) if (exe and os.path.isfile(exe) and os.access(exe, os.X_OK)) else (shutil.which(exe) if exe else None)
        if not resolved:
            self.obscura_ready = False
            return False
        self.obscura_path = resolved
        vp = os.path.join(os.path.dirname(resolved), "variant")
        if os.path.isfile(vp):
            try:
                with open(vp, "r", encoding="utf-8") as vf:
                    self.obscura_stealth_ok = vf.read().strip().lower() == "stealth"
            except OSError:
                self.obscura_stealth_ok = False
        self.obscura_ready = True
        return True

    def _run_obscura(self, url, deadline):
        if not self.obscura_enabled or self.obscura_uses >= self.obscura_max or not self._init_obscura():
            return None, "", "skip"
        rem = deadline - time.time()
        if rem <= 3:
            return None, "", "deadline"
        eff_to = max(4, min(self.obscura_timeout, int(rem) - 1))
        cmd = [
            self.obscura_path, "fetch", url, "--dump", "html",
            "--wait-until", self.obscura_wait_until, "--timeout", str(eff_to),
            "--wait", str(self.obscura_wait_s), "--quiet",
        ]
        if self.obscura_stealth_cfg and self.obscura_stealth_ok:
            cmd.append("--stealth")
        env = os.environ.copy()
        budget_ms = str(max(3000, (eff_to - 1) * 1000))
        env["OBSCURA_SCRIPT_DEADLINE_MS"] = budget_ms
        env["OBSCURA_FETCH_TIMEOUT_MS"] = budget_ms
        self.obscura_uses += 1
        proc = None
        try:
            proc = subprocess.Popen(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, errors="ignore", start_new_session=True, env=env,
            )
            out, _ = proc.communicate(timeout=eff_to + 4)
            if proc.returncode == 0 and out.strip():
                return 200, out[:self.max_bytes], "ok_obscura"
            return None, "", "obscura_err"
        except subprocess.TimeoutExpired:
            _kill_proc_group(proc)
            try:
                proc.communicate(timeout=2)
            except Exception:
                pass
            return None, "", "obscura_timeout"
        except Exception:
            _kill_proc_group(proc)
            return None, "", "obscura_err"

    def _run_pw(self, url, deadline):
        if not self.pw_enabled or self.pw_broken or self.pw_uses >= self.pw_max:
            return None, "", "skip"
        rem = deadline - time.time()
        if rem <= 4:
            return None, "", "deadline"
        eff_to = max(5, min(self.pw_timeout, int(rem) - 1))
        self.pw_uses += 1
        ua, lang = _pick_ua_lang()
        vp_w, vp_h = random.choice(self.viewports)
        locale = lang.split(",")[0].split(";")[0].strip() or "en-US"
        use_alarm = _use_sigalarm()
        old_handler, ctx, timed_out = None, None, False
        try:
            if use_alarm:
                old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
                signal.alarm(eff_to + 6)
            if self.browser is None:
                from playwright.sync_api import sync_playwright
                self.pw_cm = sync_playwright().start()
                self.browser = self.pw_cm.chromium.launch(
                    headless=True, args=["--no-sandbox", "--disable-dev-shm-usage", "--disable-gpu"]
                )
            ctx = self.browser.new_context(
                user_agent=ua, locale=locale,
                viewport={"width": vp_w, "height": vp_h},
                extra_http_headers={"Accept-Language": lang},
            )
            page = ctx.new_page()
            page.route("**/*", lambda rt: rt.abort() if rt.request.resource_type in self.block_resources else rt.continue_())
            resp = page.goto(url, wait_until=self.pw_wait_until, timeout=eff_to * 1000)
            if self.pw_settle_ms > 0:
                rem_ms = max(0, int((deadline - time.time()) * 1000) - 500)
                page.wait_for_timeout(min(self.pw_settle_ms, rem_ms))
            return (resp.status if resp else 200), page.content()[:self.max_bytes], "ok_pw"
        except _DeadlineTimeout:
            timed_out = self.pw_broken = True
            self.browser = self.pw_cm = None
            return None, "", "pw_timeout"
        except Exception:
            if self.browser is None:
                self.pw_broken = True
            return None, "", "pw_err"
        finally:
            if use_alarm:
                signal.alarm(0)
                if old_handler is not None:
                    signal.signal(signal.SIGALRM, old_handler)
            if ctx is not None and not timed_out:
                try:
                    ctx.close()
                except Exception:
                    pass

    def fetch(self, url, deadline):
        st, body, rsn = self._run_obscura(url, deadline)
        if st == 200 and body:
            return st, body, "obscura"
        if rsn == "deadline":
            return None, "", "deadline"
        st, body, rsn = self._run_pw(url, deadline)
        if st == 200 and body:
            return st, body, "playwright"
        return st, "", rsn

    def close(self):
        if self.pw_broken:
            return
        for obj, fn in ((self.browser, "close"), (self.pw_cm, "stop")):
            if obj is not None:
                try:
                    getattr(obj, fn)()
                except Exception:
                    pass


def _unescape_val(val, mode):
    s = "" if val is None else str(val)
    for step in (m.strip().lower() for m in str(mode or "none").split(",")):
        if step == "html":
            s = html.unescape(s)
        elif step == "url":
            s = unquote(s)
        elif step == "json":
            try:
                s = json.loads(f'"{s}"')
            except Exception:
                pass
    return s.strip()


def _unwrap_url(url, unwrap_param="", unwrap_rx=None):
    cur = (url or "").strip()
    if not cur:
        return ""
    if unwrap_param:
        p = _safe_urlparse(cur)
        if p and p.query:
            qs = parse_qs(p.query)
            keys = [unwrap_param] if isinstance(unwrap_param, str) else list(unwrap_param)
            for k in keys:
                if qs.get(k):
                    return unquote(html.unescape(qs[k][0])).strip()
    if unwrap_rx is not None:
        m = unwrap_rx.search(cur)
        if m:
            return unquote(html.unescape(m.group(1))).strip()
    return cur


def _clean_url(raw, base_url, unescape_mode="html"):
    s = _unescape_val(raw, unescape_mode)
    if not s or s.lower().startswith(("data:", "javascript:", "mailto:")):
        return ""
    if s.startswith("//"):
        s = urljoin(base_url, s)
    elif not s.startswith(("http://", "https://")):
        s = urljoin(base_url, s)
    return s if s.startswith(("http://", "https://")) else ""


def _json_get_path(obj, path):
    if not path or path == "$":
        return obj
    cur = obj
    for part in str(path).split("."):
        if isinstance(cur, dict) and part in cur:
            cur = cur[part]
        elif isinstance(cur, list) and part.isdigit() and int(part) < len(cur):
            cur = cur[int(part)]
        else:
            return None
    return cur


def _pick_srcset(srcset_val):
    if not srcset_val:
        return ""
    cands = []
    for m in re.finditer(r'(\S+)\s+(\d+)([wx])', srcset_val):
        u = m.group(1).strip().lstrip(",")
        num, unit = int(m.group(2)), m.group(3)
        cands.append((num if unit == "w" else num * 300, u))
    if not cands:
        return srcset_val.split(",")[0].strip().split()[0]
    cands.sort(key=lambda x: (0 if 160 <= x[0] <= 640 else 1, abs(x[0] - 360)))
    return cands[0][1]


class _DomPairParser(HTMLParser):
    def __init__(self, base_url, engine_host, skip_thumb_pats, unwrap_param, unwrap_rx):
        super().__init__(convert_charrefs=True)
        self.base_url = base_url
        self.engine_host = engine_host
        self.skip_thumb_pats = skip_thumb_pats
        self.unwrap_param = unwrap_param
        self.unwrap_rx = unwrap_rx
        self._cur_href = None
        self._in_picture = 0
        self.items = []
        self._seen = set()

    def _emit(self, raw_thumb, title=""):
        if not self._cur_href:
            return
        thumb = _clean_url(raw_thumb, self.base_url, "none")
        if not thumb or any(p in thumb.lower() for p in self.skip_thumb_pats):
            return
        page = _unwrap_url(self._cur_href, self.unwrap_param, self.unwrap_rx).split("#")[0]
        if not page.startswith(("http://", "https://")):
            return
        pp = _safe_urlparse(page)
        if not pp or pp.netloc.lower().removeprefix("www.") == self.engine_host:
            return
        sig = (page, thumb)
        if sig not in self._seen:
            self._seen.add(sig)
            self.items.append({
                "image_url": thumb, "thumb_url": thumb,
                "source_page_url": page, "title": str(title or "").strip()[:160],
            })

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a" and a.get("href"):
            self._cur_href = urljoin(self.base_url, a["href"])
        elif tag == "picture":
            self._in_picture += 1
        elif tag == "img" and self._cur_href:
            src = (a.get("src") or "").strip()
            if not src or src.lower().startswith("data:"):
                src = (a.get("data-src") or a.get("data-original") or a.get("data-lazy-src") or "").strip()
            if not src or src.lower().startswith("data:"):
                src = _pick_srcset(a.get("data-srcset") or a.get("srcset") or "")
            if src:
                self._emit(src, a.get("alt") or a.get("title") or "")
        elif tag == "source" and self._in_picture and self._cur_href:
            stype = (a.get("type") or "").strip().lower()
            if not stype or stype.startswith("image/"):
                src = _pick_srcset(a.get("data-srcset") or a.get("srcset") or a.get("src") or "")
                if src:
                    self._emit(src, "")

    def handle_endtag(self, tag):
        if tag == "a":
            self._cur_href = None
        elif tag == "picture" and self._in_picture > 0:
            self._in_picture -= 1


def _build_item(base_url, page_raw, thumb_raw, img_raw, title_raw, unescape_mode, unwrap_param, unwrap_rx, require_thumb):
    page = _unwrap_url(_clean_url(page_raw, base_url, unescape_mode), unwrap_param, unwrap_rx).split("#")[0]
    thumb = _clean_url(thumb_raw, base_url, unescape_mode)
    image = _clean_url(img_raw, base_url, unescape_mode)
    if require_thumb and not thumb:
        thumb = image
    if not image:
        image = thumb
    if not page.startswith(("http://", "https://")) or not thumb:
        return None
    return {
        "image_url": image, "thumb_url": thumb,
        "source_page_url": page, "title": _unescape_val(title_raw, unescape_mode)[:160],
    }


def _run_strategy(strategy, body, base_url, eng, skip_thumb_pats):
    cfg = eng["cfg"]
    unesc = cfg.get("unescape", "html")
    unwrap_p = cfg.get("unwrap_param", "")
    unwrap_rx = eng["unwrap_rx"]
    req_thumb = bool(cfg.get("require_thumb", True))
    f_page = cfg.get("field_page", "purl")
    f_thumb = cfg.get("field_thumb", "turl")
    f_img = cfg.get("field_image", "murl")
    f_title = cfg.get("field_title", "t")
    items, seen, soft_json = [], set(), False

    def _push(it):
        if not it:
            return
        sig = (it["source_page_url"], it["thumb_url"])
        if sig not in seen:
            seen.add(sig)
            items.append(it)

    if strategy == "attr_json":
        rx = eng["attr_rx"]
        if rx is not None:
            for m in rx.finditer(body):
                try:
                    obj = json.loads(_unescape_val(m.group(1), unesc))
                except Exception:
                    continue
                if isinstance(obj, dict):
                    _push(_build_item(
                        base_url, _json_get_path(obj, f_page), _json_get_path(obj, f_thumb),
                        _json_get_path(obj, f_img), _json_get_path(obj, f_title),
                        "none", unwrap_p, unwrap_rx, req_thumb,
                    ))
    elif strategy == "json_path":
        raw_json = body
        if eng["json_rx"] is not None:
            m = eng["json_rx"].search(body)
            raw_json = m.group(1) if m else ""
        if raw_json:
            try:
                root = json.loads(raw_json)
            except Exception:
                return [], False
            sb_key = cfg.get("soft_block_json_key", "")
            rows = _json_get_path(root, cfg.get("items_path", "results"))
            if isinstance(rows, list):
                for obj in rows:
                    if isinstance(obj, dict):
                        _push(_build_item(
                            base_url, _json_get_path(obj, f_page), _json_get_path(obj, f_thumb),
                            _json_get_path(obj, f_img), _json_get_path(obj, f_title),
                            "none", unwrap_p, unwrap_rx, req_thumb,
                        ))
            if not items and sb_key and _json_get_path(root, sb_key):
                soft_json = True
    elif strategy == "regex":
        rx = eng["item_rx"]
        if rx is not None:
            for m in rx.finditer(body):
                gd = m.groupdict()
                _push(_build_item(
                    base_url, gd.get("page"), gd.get("thumb"), gd.get("image"),
                    gd.get("title"), unesc, unwrap_p, unwrap_rx, req_thumb,
                ))
    elif strategy == "regex_chunk":
        delim = cfg.get("chunk_split", "")
        if delim:
            def _pick(rx, chunk, fld):
                if rx is not None:
                    mm = rx.search(chunk)
                    return mm.group(1) if mm else ""
                mm = re.search(r'&quot;' + re.escape(fld) + r'&quot;:&quot;(.*?)&quot;', chunk)
                return mm.group(1) if mm else ""
            for chunk in body.split(delim)[1:]:
                p_raw = _pick(eng["chunk_page_rx"], chunk, f_page) if eng["chunk_page_rx"] else chunk.split("&quot;")[0]
                t_raw = _pick(eng["chunk_thumb_rx"], chunk, f_thumb)
                i_raw = _pick(eng["chunk_img_rx"], chunk, f_img)
                ti_raw = _pick(eng["chunk_title_rx"], chunk, f_title)
                _push(_build_item(base_url, p_raw, t_raw, i_raw, ti_raw, unesc, unwrap_p, unwrap_rx, req_thumb))
    elif strategy == "dom_pairs":
        parser = _DomPairParser(base_url, eng["host"].removeprefix("www."), skip_thumb_pats, unwrap_p, unwrap_rx)
        try:
            parser.feed(body)
        except Exception:
            pass
        items = parser.items

    return items, soft_json


def _extract_items(body, base_url, eng, skip_thumb_pats):
    primary = eng["strategy"]
    items, soft_json = _run_strategy(primary, body, base_url, eng, skip_thumb_pats)
    fb = eng["fallback_strategy"]
    if len(items) < eng["min_items_ok"] and fb and fb != primary:
        fb_items, fb_soft = _run_strategy(fb, body, base_url, eng, skip_thumb_pats)
        if len(fb_items) > len(items):
            items = fb_items
        soft_json = soft_json or fb_soft
    return items, soft_json


def _compile_opt(pat, name, key, flags=re.I | re.S):
    if not pat:
        return None
    try:
        return re.compile(pat, flags)
    except re.error as e:
        _log(f"[imgq] regex invalid pada engine={name} key={key} ({e}); diabaikan")
        return None


def _load_engines():
    raw_engs = IQ.get("engines")
    if not isinstance(raw_engs, dict) or not raw_engs:
        return []
    order = list(IQ.get("order", []))
    enabled_only = set(IQ.get("enabled_engines", []))
    disabled = set(IQ.get("disabled", []))
    def_max_q = int(IQ.get("max_queries_per_engine", 3))
    def_per_page = int(IQ.get("results_per_page", 35))
    names = [n for n in order if n in raw_engs] + [n for n in raw_engs if n not in order]
    out = []
    for n in names:
        cfg = raw_engs[n]
        if not isinstance(cfg, dict) or n in disabled or not cfg.get("enabled", True):
            continue
        if enabled_only and n not in enabled_only:
            continue
        tpl = (cfg.get("url") or "").strip()
        if not tpl:
            continue
        strategy = str(cfg.get("strategy", "dom_pairs")).strip().lower()
        p = _safe_urlparse(tpl.format_map(_SafeDict(q="test", q_raw="test", page=0, page1=1, offset=0, offset1=1, count=10, token="t")))
        def_min = 3 if strategy == "dom_pairs" else 1
        out.append({
            "name": n, "cfg": cfg, "tpl": tpl,
            "host": p.netloc.lower() if p and p.netloc else "unknown",
            "strategy": strategy,
            "fallback_strategy": str(cfg.get("fallback_strategy", "")).strip().lower(),
            "mode": str(cfg.get("mode", "http_then_browser")).strip().lower(),
            "method": str(cfg.get("method", "GET")).strip().upper(),
            "count": max(1, int(cfg.get("results_per_page", def_per_page))),
            "max_q": max(1, int(cfg.get("max_queries", def_max_q))),
            "min_items_ok": max(1, int(cfg.get("min_items_for_ok", def_min))),
            "browser_for_json": bool(cfg.get("browser_for_json", False)),
            "attr_rx": _compile_opt(cfg.get("attr_regex"), n, "attr_regex"),
            "json_rx": _compile_opt(cfg.get("json_regex"), n, "json_regex"),
            "item_rx": _compile_opt(cfg.get("item_regex"), n, "item_regex"),
            "unwrap_rx": _compile_opt(cfg.get("unwrap_regex"), n, "unwrap_regex", re.I),
            "token_rx": _compile_opt(cfg.get("token_regex"), n, "token_regex"),
            "chunk_page_rx": _compile_opt(cfg.get("chunk_page_regex"), n, "chunk_page_regex"),
            "chunk_thumb_rx": _compile_opt(cfg.get("chunk_thumb_regex"), n, "chunk_thumb_regex"),
            "chunk_img_rx": _compile_opt(cfg.get("chunk_image_regex"), n, "chunk_image_regex"),
            "chunk_title_rx": _compile_opt(cfg.get("chunk_title_regex"), n, "chunk_title_regex"),
            "ok_new": 0, "ok_filtered": 0, "empty_200": 0, "soft_block_200": 0,
            "captcha_200": 0, "http_blk": 0, "err": 0, "browser_ok": 0, "raw_items": 0,
            "c_fail": 0, "c_empty": 0, "c_blk": 0, "c_err": 0,
            "pass_used": 0, "total_used": 0, "tripped": False, "trip_reason": "",
        })
    return out


def _get_token(eng, q, token_cache, deadline):
    turl_tpl = (eng["cfg"].get("token_url") or "").strip()
    if not turl_tpl or eng["token_rx"] is None:
        return "", True
    per_q = bool(eng["cfg"].get("token_per_query", "{q}" in turl_tpl))
    ckey = (eng["name"], q) if per_q else (eng["name"], "")
    if ckey in token_cache:
        return token_cache[ckey], True
    turl = turl_tpl.format_map(_SafeDict(q=quote_plus(q), q_raw=q))
    try:
        st, hdrs, raw, _ = _http_read(
            turl, int(IQ.get("query_timeout_seconds", 18)), 400_000, deadline,
            "text/html,application/json,*/*;q=0.8", extra_headers=eng["cfg"].get("headers"),
        )
        if st != 200 or not raw:
            return "", False
        m = eng["token_rx"].search(_decode_body(raw, hdrs, 400_000))
        if not m:
            return "", False
        tok = m.group(1).strip()
        token_cache[ckey] = tok
        return tok, True
    except Exception:
        return "", False


def _classify_response(status, body, reason, raw_count, min_items_ok, soft_json, cap_pats, soft_pats, empty_pats):
    if reason in ("robots", "deadline", "token_err"):
        return reason
    if reason in ("http_blocked", "challenge_202"):
        return reason
    if reason == "timeout":
        return "timeout"
    if reason == "error" or status != 200:
        return f"http_{status}" if (status and status != 200) else "error"
    if not body or not body.strip():
        return "empty_200"
    if raw_count >= min_items_ok:
        return "ok_with_results"
    if soft_json:
        return "soft_block_200"
    low = body.lower()
    if any(p in low for p in cap_pats):
        return "captcha_200"
    if any(p in low for p in soft_pats):
        return "soft_block_200"
    if any(p in low for p in empty_pats):
        return "empty_200"
    return "empty_200"


def _fetch_engine_query(eng, q, page, token_cache, browser, deadline, skip_thumb_pats, cap_pats, soft_pats, empty_pats):
    tok, tok_ok = _get_token(eng, q, token_cache, deadline)
    if not tok_ok:
        return None, "token_err", [], "http", 0
    ctx = _SafeDict(
        q=quote_plus(q), q_raw=q, page=page, page1=page + 1,
        offset=page * eng["count"], offset1=page * eng["count"] + 1,
        count=eng["count"], token=quote_plus(tok),
        p=page, p20=page * 20 + 1, p30=page * 30,
    )
    url = eng["tpl"].format_map(ctx)
    post_tpl = eng["cfg"].get("post_body")
    data = post_tpl.format_map(ctx).encode("utf-8") if (eng["method"] == "POST" and post_tpl) else None
    q_to = int(IQ.get("query_timeout_seconds", 18))
    max_b = int(IQ.get("max_body_bytes", 800_000))
    accept = "application/json,text/html,application/xhtml+xml,*/*;q=0.8" if eng["strategy"] == "json_path" else "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8"

    status, body, reason, via = None, "", "ok", "http"
    items, soft_json = [], False
    if eng["mode"] != "browser":
        if not _allowed(url, deadline):
            return None, "robots", [], "http", 0
        try:
            st, hdrs, raw, _ = _http_read(
                url, q_to, max_b, deadline, accept,
                extra_headers=eng["cfg"].get("headers"), method=eng["method"], data=data,
            )
            status = st
            body = _decode_body(raw, hdrs, max_b)
            if st == 202:
                reason = "challenge_202"
        except Exception as e:
            code = getattr(e, "code", None)
            status = code
            if code in (401, 403, 429):
                reason = "http_blocked"
            elif isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(getattr(e, "reason", None), (TimeoutError, _DeadlineTimeout)):
                reason = "timeout"
            else:
                reason = "error"
        if status == 200 and body and reason == "ok":
            items, soft_json = _extract_items(body, url, eng, skip_thumb_pats)
        outcome = _classify_response(status, body, reason, len(items), eng["min_items_ok"], soft_json, cap_pats, soft_pats, empty_pats)
    else:
        outcome = "empty_200"

    allow_brw = (eng["mode"] == "browser") or (
        eng["mode"] == "http_then_browser"
        and outcome in _FALLBACK_OUTCOMES
        and (eng["strategy"] != "json_path" or eng["browser_for_json"])
    )
    if allow_brw and browser.enabled() and time.time() < deadline:
        bs, bbody, bvia = browser.fetch(url, deadline)
        if bs == 200 and bbody:
            bitems, bsoft = _extract_items(bbody, url, eng, skip_thumb_pats)
            bout = _classify_response(bs, bbody, "ok", len(bitems), eng["min_items_ok"], bsoft, cap_pats, soft_pats, empty_pats)
            if bout == "ok_with_results" or eng["mode"] == "browser":
                status, outcome, items, via = bs, bout, bitems, bvia
    return status, outcome, items, via, len(items)


def _normalize_candidate(url, skip_domains, skip_host_subs, skip_url_subs, skip_seed_hosts):
    p = _safe_urlparse(url)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return None, None, "drop_invalid"
    if p.path.lower().endswith(_NON_PAGE_EXTS):
        return None, None, "drop_invalid"
    low_url = url.lower().split("#")[0]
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
    if (
        (d["face"] > float(THR.get("human_face", 0.60)) and d["hand"] > float(THR.get("human_hand", 0.50))
         and d["person"] > float(THR.get("human_person", 0.60)) and d["skin_ratio"] >= float(THR.get("human_skin_min", 0.0)))
        or (d["hand"] >= float(THR.get("hand_strong", 0.70)) and d["skin_ratio"] >= float(THR.get("hand_skin_min", 0.25)))
        or (d["face"] >= float(THR.get("face_strong", 0.65)) and d["skin_ratio"] >= float(THR.get("face_skin_min", 0.08)))
    ):
        return "skip-human"
    if d["mannequin_likely"]:
        return "sexy-mannequin"
    if is_flat_lay:
        if (d["face"] <= float(THR.get("flat_lay_max_face", 0.35))
                and d["hand"] <= float(THR.get("flat_lay_max_hand", 0.30))
                and d["person"] <= float(THR.get("flat_lay_max_person", 0.45))):
            return "sexy-flatlay"
        return "skip-unclear"
    if (d["person"] > float(THR.get("mannequin_person_min", 0.40))
            and d["face"] <= float(THR.get("soft_face_max", 0.25))
            and d["hand"] <= float(THR.get("soft_hand_max", 0.30))):
        return "sexy-person"
    return "skip-unclear"


def _is_image_ct(headers):
    ct = (headers.get("Content-Type") or "").lower().split(";")[0].strip()
    return (not ct) or ct.startswith("image/")


def _trip(eng, reason):
    if not eng["tripped"]:
        eng["tripped"] = True
        eng["trip_reason"] = reason
        _log(
            f"[imgq] engine={eng['name']} ({eng['host']}) TRIPPED reason={reason} "
            f"(ok_n={eng['ok_new']} ok_f={eng['ok_filtered']} emp200={eng['empty_200']} "
            f"soft200={eng['soft_block_200']} cap200={eng['captcha_200']} blk={eng['http_blk']} err={eng['err']})"
        )


def _write_queue(path, rows, stats):
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    tmp = f"{path}.tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")
        f.write(json.dumps({"summary": True, "hosts": len(rows), "stats": stats, "ts": int(time.time())}) + "\n")
    os.replace(tmp, path)


def run(minutes=None, skip_domains=None, seen_hosts=None):
    from detect import detect

    if minutes is None:
        minutes = float(os.environ.get("IMAGE_QUEUE_MINUTES") or os.environ.get("MINUTES") or IQ.get("minutes", 10))
    start_ts = time.time()
    run_s = max(30.0, float(minutes) * 60.0)
    margin = min(float(RUN.get("deadline_margin_seconds", 25)), run_s * 0.1)
    deadline = start_ts + run_s - margin

    engines = _load_engines()
    queries = list(IQ.get("queries", []))
    pages_per_query = max(1, int(IQ.get("pages_per_query", 2)))
    allow_second_pass = bool(IQ.get("allow_second_pass", True))
    max_passes = max(1, int(IQ.get("max_passes", 4)))
    max_fail = max(1, int(IQ.get("max_consecutive_failures", 3)))
    max_empty = max(1, int(IQ.get("max_consecutive_empty", max_fail)))
    max_host_fail = max(1, int(IQ.get("max_host_consecutive_failures", 4)))
    query_delay = float(IQ.get("query_delay_seconds", 1.2))
    thumb_delay = float(IQ.get("delay_seconds", 0.3))
    thumb_to = int(IQ.get("thumb_timeout_seconds", 10))
    max_img_bytes = int(RUN.get("max_image_bytes", 2_000_000))
    min_dim = int(THR.get("min_thumb_dim", RUN.get("min_image_dim", 48)))
    max_thumbs_host = int(IQ.get("max_thumbs_per_host", 4))
    max_human_host = int(IQ.get("max_human_per_host", 2))
    max_total_thumbs = int(IQ.get("max_total_thumbs", 450))
    max_hosts = int(IQ.get("max_hosts", 120))
    max_c_terr = int(IQ.get("max_consecutive_thumb_errors", 15))
    flat_kws = tuple(k.lower() for k in IQ.get("flat_lay_keywords", ["flat lay", "flat-lay", "flatlay"]))
    skip_thumb_pats = tuple(s.lower() for s in IQ.get("skip_thumb_patterns", ["logo", "icon", "sprite", "avatar", "favicon", ".svg"]))
    cap_pats = tuple(s.lower() for s in DISC.get("captcha_patterns", []))
    soft_pats = tuple(s.lower() for s in IQ.get("soft_block_patterns", []))
    empty_pats = tuple(s.lower() for s in IQ.get("empty_patterns", []))

    w_man, w_flat = int(THR.get("weight_mannequin", 3)), int(THR.get("weight_flatlay", 2))
    w_pers, w_hum = int(THR.get("weight_person", 1)), int(THR.get("weight_human", 4))

    eng_hosts = {e["host"].removeprefix("www.") for e in engines if e["host"] != "unknown"}
    skip_doms = (
        {d.lower() for d in DISC.get("skip_domains", [])}
        | {d.lower() for d in IQ.get("skip_domains", [])}
        | eng_hosts
    )
    if skip_domains:
        skip_doms |= {d.lower().removeprefix("www.") for d in skip_domains}
    skip_hsubs = tuple(s.lower() for s in list(DISC.get("skip_host_substrings", [])) + list(IQ.get("skip_host_substrings", [])))
    skip_usubs = tuple(s.lower() for s in IQ.get("skip_url_substrings", ["etsy.com/listing"]))
    skip_seeds = _seed_hosts() if DISC.get("skip_seed_stores", True) else set()
    seen_hashes = _load_seen(SEEN_FILE)
    seen_hosts_norm = {h.lower().removeprefix("www.") for h in (seen_hosts or ())}

    stats = {
        "queries_run": 0, "ok_new": 0, "ok_filtered": 0, "empty_200": 0,
        "soft_block_200": 0, "captcha_200": 0, "http_blocked": 0, "query_err": 0,
        "items_raw": 0, "thumbs": 0, "sexy_hosts": 0,
        "sexy_mannequin": 0, "sexy_flatlay": 0, "sexy_person": 0,
        "skip_human": 0, "skip_unclear": 0, "skipped_seen": 0,
        "drop_skip_domain": 0, "drop_skip_sub": 0, "drop_skip_url": 0, "drop_seed": 0, "drop_invalid": 0,
        "thumb_err": 0, "detector_dead": 0, "passes": 0,
    }
    _log(
        f"[imgq] start min={round(run_s / 60, 1)} eng={len(engines)} q={len(queries)} "
        f"pages={pages_per_query} second_pass={int(allow_second_pass)} seen={len(seen_hashes)} salt={'on' if DEDUP_SALT else 'off'}"
    )
    if not engines or not queries:
        _log("[imgq] tidak ada engine aktif atau query; lanjut ke main.py")
        return [], stats

    tasks = deque((q_idx, q, page) for page in range(pages_per_query) for q_idx, q in enumerate(queries))
    tried_by = {}
    host_fail, host_tripped = {}, set()
    seen_pages, seen_thumbs, host_map, token_cache = set(), set(), {}, {}
    c_terr, detector_dead = 0, False
    browser = _BrowserFallback()
    rank_map = {"sexy-mannequin": 3, "sexy-flatlay": 2, "sexy-person": 1}

    try:
        for pass_num in range(1, max_passes + 1):
            if not tasks or time.time() >= deadline or detector_dead or stats["thumbs"] >= max_total_thumbs:
                break
            if pass_num > 1 and not allow_second_pass:
                break
            alive = [e for e in engines if not e["tripped"] and e["host"] not in host_tripped]
            if not alive:
                _log("[imgq] semua engine/host sudah trip; akhiri fase image_queue")
                break
            for e in alive:
                e["pass_used"] = 0
            # Di putaran lanjutan, prioritaskan engine yang terbukti pernah menghasilkan ok_with_results
            if pass_num > 1:
                alive.sort(key=lambda e: (-(e["ok_new"] + e["ok_filtered"]), -e["ok_new"]))
            stats["passes"] = pass_num
            pass_runs = 0
            rr_idx = 0
            _log(f"[imgq] pass {pass_num} start (tasks={len(tasks)} alive={len(alive)})")

            while tasks and time.time() < deadline and not detector_dead and stats["thumbs"] < max_total_thumbs:
                eligible = [e for e in alive if not e["tripped"] and e["host"] not in host_tripped and e["pass_used"] < e["max_q"]]
                if not eligible:
                    break
                eng = eligible[rr_idx % len(eligible)]
                rr_idx += 1

                picked = None
                for _ in range(len(tasks)):
                    cand = tasks.popleft()
                    tkey = (cand[0], cand[2])
                    if eng["name"] not in tried_by.get(tkey, ()):
                        picked = cand
                        break
                    tasks.append(cand)
                if picked is None:
                    # Semua sisa task sudah pernah dicoba oleh engine ini
                    eng["pass_used"] = eng["max_q"]
                    continue

                q_idx, q, page = picked
                tkey = (q_idx, page)
                tried_by.setdefault(tkey, set()).add(eng["name"])
                if stats["queries_run"] > 0:
                    _sleep_until(query_delay, deadline)
                if time.time() >= deadline:
                    break

                eng["pass_used"] += 1
                eng["total_used"] += 1
                stats["queries_run"] += 1
                pass_runs += 1
                st_code, outcome, items, via, raw_cnt = _fetch_engine_query(
                    eng, q, page, token_cache, browser, deadline,
                    skip_thumb_pats, cap_pats, soft_pats, empty_pats,
                )
                if outcome == "deadline":
                    break
                if via in ("obscura", "playwright"):
                    eng["browser_ok"] += 1

                if outcome == "ok_with_results":
                    eng["raw_items"] += raw_cnt
                    stats["items_raw"] += raw_cnt
                    eng["c_fail"] = eng["c_empty"] = eng["c_blk"] = eng["c_err"] = 0
                    host_fail[eng["host"]] = 0
                    is_flat = any(kw in q.lower() for kw in flat_kws)
                    new_cands = 0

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
                        new_cands += 1

                        _sleep_until(thumb_delay, deadline)
                        if time.time() >= deadline:
                            break
                        try:
                            tst, _, raw_img, ok_ct = _http_read(
                                turl, thumb_to, max_img_bytes, deadline,
                                "image/avif,image/webp,image/apng,image/*,*/*;q=0.8",
                                accept_check=_is_image_ct,
                            )
                            if tst != 200 or not ok_ct or not raw_img:
                                stats["thumb_err"] += 1
                                c_terr += 1
                                continue
                            d = detect(raw_img, min_dim=min_dim)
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
                                "queries": set(), "engines": set(),
                                "best_label": "", "best_rank": 0, "best_detected": d, "ts": int(time.time()),
                            }
                            host_map[key] = rec
                        rec["checked"] += 1
                        rec["queries"].add(q_idx)
                        rec["engines"].add(eng["name"])
                        if lab.startswith("sexy-") and len(rec["sample_pages"]) < 3 and purl not in rec["sample_pages"]:
                            rec["sample_pages"].append(purl)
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

                    if new_cands > 0:
                        eng["ok_new"] += 1; stats["ok_new"] += 1
                        sub = "ok_new"
                    else:
                        eng["ok_filtered"] += 1; stats["ok_filtered"] += 1
                        sub = "ok_filtered"
                    _log(f"[imgq] eng={eng['name']} q={q_idx + 1}/{len(queries)} p{page + 1} status=200 outcome={sub} raw={raw_cnt} new={new_cands} via={via}")
                else:
                    # Kembalikan task ke antrean untuk fallback oleh engine lain yang masih sehat
                    other_left = any(
                        (not e["tripped"] and e["host"] not in host_tripped and e["name"] not in tried_by[tkey])
                        for e in engines
                    )
                    if other_left:
                        tasks.appendleft(picked)
                    eng["c_fail"] += 1
                    if outcome == "empty_200":
                        eng["empty_200"] += 1; stats["empty_200"] += 1; eng["c_empty"] += 1
                        if eng["c_empty"] >= max_empty or eng["c_fail"] >= max_fail:
                            _trip(eng, "empty_200")
                    elif outcome == "soft_block_200":
                        eng["soft_block_200"] += 1; stats["soft_block_200"] += 1; eng["c_blk"] += 1
                        host_fail[eng["host"]] = host_fail.get(eng["host"], 0) + 1
                        if eng["c_blk"] >= max_fail or eng["c_fail"] >= max_fail:
                            _trip(eng, "soft_block_200")
                    elif outcome == "captcha_200":
                        eng["captcha_200"] += 1; stats["captcha_200"] += 1; eng["c_blk"] += 1
                        host_fail[eng["host"]] = host_fail.get(eng["host"], 0) + 1
                        if eng["c_blk"] >= max_fail or eng["c_fail"] >= max_fail:
                            _trip(eng, "captcha_200")
                    elif outcome in ("http_blocked", "challenge_202", "robots"):
                        eng["http_blk"] += 1; stats["http_blocked"] += 1; eng["c_blk"] += 1
                        host_fail[eng["host"]] = host_fail.get(eng["host"], 0) + 1
                        if eng["c_blk"] >= max_fail or eng["c_fail"] >= max_fail:
                            _trip(eng, outcome)
                    else:
                        eng["err"] += 1; stats["query_err"] += 1; eng["c_err"] += 1
                        if eng["c_err"] >= max_fail or eng["c_fail"] >= max_fail:
                            _trip(eng, outcome)
                    if host_fail.get(eng["host"], 0) >= max_host_fail and eng["host"] not in host_tripped:
                        host_tripped.add(eng["host"])
                        _log(f"[imgq] host={eng['host']} TRIPPED ({host_fail[eng['host']]} gagal/blokir beruntun)")
                    _log(f"[imgq] eng={eng['name']} q={q_idx + 1}/{len(queries)} p{page + 1} status={st_code} outcome={outcome} raw=0 via={via}")

            if pass_runs == 0:
                _log("[imgq] tidak ada progres di putaran ini; berhenti")
                break
    finally:
        browser.close()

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
            "key": rec["key"], "key_hash": rec["key_hash"], "target_url": rec["target_url"],
            "sample_pages": rec["sample_pages"], "queue_score": q_score, "hits_total": rec["checked"],
            "hits_mannequin": rec["hits_mannequin"], "hits_flatlay": rec["hits_flatlay"],
            "hits_person": rec["hits_person"], "hits_human": rec["hits_human"], "hits_unclear": rec["hits_unclear"],
            "queries_count": len(rec["queries"]), "engines": sorted(rec["engines"]),
            "best_label": rec["best_label"], "best_detected": rec["best_detected"], "ts": rec["ts"],
        })

    rows.sort(key=lambda r: (-r["queue_score"], -r["hits_mannequin"], -(r["hits_flatlay"] + r["hits_person"]), -r["hits_total"]))
    rows = rows[:max_hosts]
    stats["sexy_hosts"] = len(rows)
    stats["engines"] = [
        {k: e[k] for k in (
            "name", "host", "ok_new", "ok_filtered", "empty_200", "soft_block_200",
            "captcha_200", "http_blk", "err", "browser_ok", "raw_items", "total_used", "tripped", "trip_reason",
        )}
        for e in engines if e["total_used"] > 0 or e["tripped"]
    ]
    _log(f"[imgq] done hosts={len(rows)} stats={json.dumps(stats)}")
    return rows, stats


if __name__ == "__main__":
    rows, stats = run()
    _write_queue(OUTPUT_FILE, rows, stats)
    
