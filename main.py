#!/usr/bin/env python3
"""Polite catalog index crawler: HTTP stdlib -> Obscura (Rust) -> Playwright."""
import gzip, hashlib, html, io, json, math, os, random, re, shutil, signal
import subprocess, sys, threading, time, tomllib, urllib.error, urllib.request
import urllib.robotparser
from collections import Counter, deque
from urllib.parse import quote_plus, unquote, urljoin, urlparse
from detect import detect
from dom import parse, products_from_jsonld, sitemap_urls

DEFAULT_UA = "CatalogIndex/1.0 (polite catalog indexer)"
with open(os.environ.get("CONFIG", "config.toml"), "rb") as _f:
    CFG = tomllib.load(_f)
RUN, HTTP, FILT, DISC = CFG["run"], CFG.get("http", {}), CFG["filter"], CFG["discovery"]
SEEDS, ENG_CFG, BROW = CFG.get("seeds", {}), CFG.get("engines", {}), CFG.get("browser", {})
RATES = {k.upper(): float(v) for k, v in CFG.get("currency_rates", {"USD": 1.0}).items()}

START_TS = time.time()
RUN_SECONDS = int(os.environ.get("MINUTES") or RUN["minutes"]) * 60
DEADLINE = START_TS + RUN_SECONDS
SOFT_DEADLINE = DEADLINE - min(RUN.get("deadline_margin_seconds", 25), max(0.0, RUN_SECONDS * 0.1))
MAX_STORES = int(os.environ.get("MAX_STORES") or RUN["max_stores"])
SEEN_FILE = os.environ.get("SEEN_FILE") or RUN["seen_file"]
DEDUP_SALT = os.environ.get("DEDUP_SALT", "")
RESPECT_ENGINE_ROBOTS = bool(RUN.get("respect_robots_for_engines", True))
RESPECT_STORE_ROBOTS = bool(RUN.get("respect_robots_for_stores", True))
BROW_FOR_ENGINES = bool(BROW.get(
    "use_for_engines",
    RUN.get("use_obscura_fallback", False) or RUN.get("use_playwright_fallback", False),
))
BROW_FOR_STORES = bool(RUN.get("browser_fallback_for_stores", BROW.get("use_for_stores", True)))
MIN_HTML_BYTES = int(RUN.get("browser_fallback_min_html_bytes", 1200))
STORE_MAX_SECONDS = int(RUN.get("store_max_seconds", 75))
EARLY_STOP_HUMAN = int(RUN.get("early_stop_human_hits", 1))
UA_POOL = list(HTTP.get("user_agents") or RUN.get("user_agents") or [DEFAULT_UA])
LANG_POOL = list(HTTP.get("accept_languages") or RUN.get("accept_languages") or ["en-US,en;q=0.9"])
OUT = open(os.environ.get("OUT", "out.jsonl"), "a", encoding="utf-8")
_robots = {}
_last_progress_ts = START_TS

STATS = {
    "discovered": 0, "seed_candidates": 0, "skipped_seen": 0,
    "tried": 0, "skipped_fail": 0, "analyzed": 0, "store_timeouts": 0, "early_stops": 0,
    "drop_invalid": 0, "drop_skip_domain": 0, "drop_skip_sub": 0, "drop_seed": 0,
    "fetch_ok": 0, "fetch_blocked": 0, "robots_blocked": 0, "robots_err": 0,
    "http_blocked": 0, "challenge_202": 0, "captcha_blocked": 0,
    "fetch_timeout": 0, "fetch_err": 0,
    "obscura_ok": 0, "obscura_err": 0, "pw_ok": 0, "pw_err": 0,
    "img_ok": 0, "img_err": 0, "snowball_queued": 0, "snowball_analyzed": 0, "errors": 0,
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
_PAG_RE = re.compile(r'\{(?:page|page1|offset|offset1|p|p20|p30)\}')

class _DeadlineTimeout(TimeoutError):
    pass

class _SafeDict(dict):
    def __missing__(self, key):
        return ""

def _alarm_handler(signum, frame):
    raise _DeadlineTimeout("batas wall-clock tercapai")

def _log(msg):
    print(msg, flush=True)

def _use_sigalarm():
    return hasattr(signal, "SIGALRM") and threading.current_thread() is threading.main_thread()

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

def _maybe_progress(force=False):
    global _last_progress_ts
    now = time.time()
    if not force and (now - _last_progress_ts) < RUN.get("progress_every_seconds", 60):
        return
    _last_progress_ts = now
    _log(
        f"[progress] t={int(now - START_TS)}s disc={STATS['discovered']} seen={STATS['skipped_seen']} "
        f"try={STATS['tried']} an={STATS['analyzed']} fail={STATS['skipped_fail']} sto={STATS['store_timeouts']} "
        f"drop={STATS['drop_skip_domain']}/{STATS['drop_skip_sub']}/{STATS['drop_seed']}/{STATS['drop_invalid']} "
        f"ok={STATS['fetch_ok']} blk={STATS['fetch_blocked']} "
        f"(rob={STATS['robots_blocked']}/{STATS['robots_err']} http={STATS['http_blocked']} "
        f"c202={STATS['challenge_202']} cap={STATS['captcha_blocked']}) "
        f"brw=obs:{STATS['obscura_ok']}/{STATS['obscura_err']},pw:{STATS['pw_ok']}/{STATS['pw_err']} "
        f"to={STATS['fetch_timeout']} img={STATS['img_ok']}/{STATS['img_err']} es={STATS['early_stops']}"
    )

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

def _http_read(req, timeout, max_bytes, deadline=None, accept_check=None):
    eff_deadline = DEADLINE if deadline is None else min(DEADLINE, deadline)
    remaining = eff_deadline - time.time()
    if remaining <= 0:
        raise _DeadlineTimeout("deadline tercapai")
    eff_timeout = max(1, min(math.ceil(timeout), math.ceil(remaining)))
    use_alarm = _use_sigalarm()
    old_handler = None
    req_deadline = time.monotonic() + eff_timeout + 1.0
    try:
        if use_alarm:
            old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
            signal.alarm(eff_timeout + 2)
        with urllib.request.urlopen(req, timeout=eff_timeout) as r:
            if accept_check is not None and not accept_check(r.headers):
                return r.status, r.headers, b"", False
            chunks, total = [], 0
            while total < max_bytes:
                if time.monotonic() > req_deadline or time.time() >= eff_deadline:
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

def _hash_key(key):
    return hashlib.sha256(f"{DEDUP_SALT}:{key.lower()}".encode("utf-8")).hexdigest()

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
    if not path:
        return
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    keys = list(seen_dict.keys())[-limit:]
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

def _looks_like_captcha(body):
    low = body.lower()
    return any(p in low for p in CAPTCHA_PATS)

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
            req = urllib.request.Request(robots_url, headers={"User-Agent": DEFAULT_UA})
            _, hdrs, raw_bytes, _ = _http_read(req, RUN["robots_timeout_seconds"], 100_000, deadline=deadline)
            rp.parse(_decode_body(raw_bytes, hdrs, 100_000).splitlines())
            _robots[host] = rp
        except urllib.error.HTTPError as e:
            if e.code in (404, 410):
                _robots[host] = None
            elif e.code in (401, 403):
                _robots[host] = "DENY"
            else:
                STATS["robots_err"] += 1
                _robots[host] = "DENY"
        except Exception:
            STATS["robots_err"] += 1
            _robots[host] = "DENY"
    entry = _robots[host]
    if entry == "DENY" or (entry is not None and not entry.can_fetch(DEFAULT_UA, url)):
        STATS["robots_blocked"] += 1
        STATS["fetch_blocked"] += 1
        return False
    return True

def _build_headers(accept_hdr, is_engine=False):
    ua, lang = _pick_ua_lang()
    hdrs = {"User-Agent": ua, "Accept-Language": lang, "Accept": accept_hdr}
    if is_engine or ua.startswith("Mozilla/"):
        hdrs["Upgrade-Insecure-Requests"] = "1"
    return hdrs

def fetch_ex(url, accept_types=("html", "xhtml", "json", "xml", "rss"), deadline=None, check_robots=True, is_engine=False):
    eff_deadline = SOFT_DEADLINE if deadline is None else min(SOFT_DEADLINE, deadline)
    if time.time() >= eff_deadline:
        return None, "", "deadline"
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None, "", "invalid_url"
    if check_robots and not _allowed(url, deadline=eff_deadline):
        return None, "", "robots"
    delay = RUN.get("engine_delay_seconds", RUN["delay_seconds"]) if is_engine else RUN["delay_seconds"]
    _sleep_until(delay, eff_deadline)
    if time.time() >= eff_deadline:
        return None, "", "deadline"
    req = urllib.request.Request(
        url,
        headers=_build_headers("text/html,application/xhtml+xml,application/xml,application/json;q=0.9,*/*;q=0.8", is_engine),
    )

    def _ct_ok(headers):
        ct = (headers.get("Content-Type") or "").lower().split(";")[0].strip()
        return (not ct) or (not accept_types) or any(t in ct for t in accept_types)

    try:
        status, hdrs, raw_bytes, accepted = _http_read(
            req, RUN["timeout_seconds"], RUN["max_body_bytes"], deadline=eff_deadline, accept_check=_ct_ok
        )
        if status == 202:
            STATS["challenge_202"] += 1
            STATS["fetch_blocked"] += 1
            return status, _decode_body(raw_bytes, hdrs, RUN["max_body_bytes"]), "challenge_202"
        STATS["fetch_ok"] += 1
        if not accepted:
            return status, "", "filtered_ct"
        return status, _decode_body(raw_bytes, hdrs, RUN["max_body_bytes"]), "ok"
    except Exception as e:
        code = getattr(e, "code", None)
        reason_obj = getattr(e, "reason", None)
        if code in (401, 403, 429):
            STATS["http_blocked"] += 1
            STATS["fetch_blocked"] += 1
            return code, "", "http_blocked"
        if isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(reason_obj, (TimeoutError, _DeadlineTimeout)):
            STATS["fetch_timeout"] += 1
            return code, "", "timeout"
        STATS["fetch_err"] += 1
        return code, "", "error"

def fetch_image(url, deadline=None):
    eff_deadline = SOFT_DEADLINE if deadline is None else min(SOFT_DEADLINE, deadline)
    if time.time() >= eff_deadline:
        return None
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None
    if RESPECT_STORE_ROBOTS and not _allowed(url, deadline=eff_deadline):
        return None
    _sleep_until(RUN["image_delay_seconds"], eff_deadline)
    if time.time() >= eff_deadline:
        return None
    req = urllib.request.Request(url, headers=_build_headers("image/avif,image/webp,image/apng,image/*,*/*;q=0.8"))
    def _is_img(h):
        ct = (h.get("Content-Type") or "").lower().split(";")[0].strip()
        return (not ct) or ct.startswith("image/")
    try:
        _, _, raw_bytes, accepted = _http_read(
            req, RUN["timeout_seconds"], RUN["max_image_bytes"], deadline=eff_deadline, accept_check=_is_img
        )
        if not accepted or not raw_bytes:
            return None
        STATS["img_ok"] += 1
        return raw_bytes
    except Exception as e:
        code = getattr(e, "code", None)
        if code in (401, 403, 429):
            STATS["http_blocked"] += 1
            STATS["fetch_blocked"] += 1
        elif isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(getattr(e, "reason", None), (TimeoutError, _DeadlineTimeout)):
            STATS["fetch_timeout"] += 1
            STATS["img_err"] += 1
        else:
            STATS["img_err"] += 1
        return None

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

class _BrowserFetcher:
    def __init__(self):
        self.obscura_enabled = bool(RUN.get("use_obscura_fallback", bool(BROW.get("obscura_cmd"))))
        self.obscura_cmd = list(BROW.get("obscura_cmd") or [])
        self.obscura_bin = (os.environ.get("OBSCURA_BIN") or RUN.get("obscura_bin") or BROW.get("obscura_bin") or "").strip()
        self.obscura_path = None
        self.obscura_ready = None
        self.obscura_stealth_cfg = bool(RUN.get("obscura_stealth", BROW.get("obscura_stealth", True)))
        self.obscura_stealth_ok = False
        self.obscura_timeout = max(4, int(RUN.get("obscura_timeout_seconds", BROW.get("timeout_seconds", 18))))
        wu = str(RUN.get("obscura_wait_until", "domcontentloaded")).strip().lower()
        self.obscura_wait_until = wu if wu in ("load", "domcontentloaded", "networkidle0") else "domcontentloaded"
        self.obscura_wait_s = max(0, int(RUN.get("obscura_wait_seconds", 2)))
        self.obscura_uses = 0
        self.obscura_max = int(RUN.get("obscura_max_uses_per_run", BROW.get("obscura_max_uses", 60)))
        self._obs_err_logged = 0

        self.pw_enabled = bool(RUN.get("use_playwright_fallback", BROW.get("use_playwright", False)))
        self.pw_broken = False
        self.pw_uses = 0
        self.pw_max = int(RUN.get("playwright_max_uses_per_run", BROW.get("playwright_max_uses", 20)))
        self.pw_timeout = max(5, int(RUN.get("playwright_timeout_seconds", BROW.get("timeout_seconds", 20))))
        pwu = str(RUN.get("playwright_wait_until", "domcontentloaded")).strip().lower()
        self.pw_wait_until = pwu if pwu in ("load", "domcontentloaded", "networkidle", "commit") else "domcontentloaded"
        self.pw_settle_ms = max(0, int(RUN.get("playwright_settle_ms", BROW.get("wait_after_load_ms", 1200))))
        self.pw_cm = None
        self.browser = None
        self._pw_err_logged = 0
        self.viewports = _parse_viewports(HTTP.get("viewports") or BROW.get("viewports"))
        self.block_resources = set(BROW.get("block_resources") or ["media", "font"])

    def enabled(self):
        has_obs = self.obscura_enabled and (self.obscura_ready is not False) and self.obscura_uses < self.obscura_max
        has_pw = self.pw_enabled and not self.pw_broken and self.pw_uses < self.pw_max
        return has_obs or has_pw

    def _init_obscura(self):
        if self.obscura_ready is not None:
            return self.obscura_ready
        exe = self.obscura_cmd[0] if self.obscura_cmd else self.obscura_bin
        resolved = None
        if exe:
            if os.path.isfile(exe) and os.access(exe, os.X_OK):
                resolved = os.path.abspath(exe)
            else:
                resolved = shutil.which(exe)
        if not resolved:
            self.obscura_ready = False
            _log(f"[browser] obscura tidak ditemukan/tidak executable ({exe or '-'}); nonaktif")
            return False
        self.obscura_path = resolved
        variant_path = os.path.join(os.path.dirname(resolved), "variant")
        if os.path.isfile(variant_path):
            try:
                with open(variant_path, "r", encoding="utf-8") as vf:
                    self.obscura_stealth_ok = vf.read().strip().lower() == "stealth"
            except OSError:
                self.obscura_stealth_ok = False
        self.obscura_ready = True
        _log(f"[browser] obscura aktif (stealth={1 if (self.obscura_stealth_cfg and self.obscura_stealth_ok) else 0} wu={self.obscura_wait_until})")
        return True

    def _run_obscura(self, url, ua, deadline):
        if not self.obscura_enabled or self.obscura_uses >= self.obscura_max or not self._init_obscura():
            return None, "", "skip"
        rem = deadline - time.time()
        if rem <= 3:
            return None, "", "deadline"
        eff_to = max(4, min(self.obscura_timeout, int(rem) - 1))
        if self.obscura_cmd:
            cmd = [a.format_map(_SafeDict(url=url, ua=ua, timeout=eff_to)) for a in self.obscura_cmd]
        else:
            cmd = [
                self.obscura_path, "fetch", url,
                "--dump", "html",
                "--wait-until", self.obscura_wait_until,
                "--timeout", str(eff_to),
                "--wait", str(self.obscura_wait_s),
                "--quiet",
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
            out, err = proc.communicate(timeout=eff_to + 4)
            if proc.returncode == 0 and out.strip():
                STATS["obscura_ok"] += 1
                return 200, out[:RUN["max_body_bytes"]], "ok_obscura"
            STATS["obscura_err"] += 1
            if self._obs_err_logged < 3:
                self._obs_err_logged += 1
                note = "stealth_unsupported" if "stealth" in (err or "").lower() else f"rc={proc.returncode}"
                _log(f"[browser] obscura gagal ({note})")
            return None, "", "obscura_err"
        except subprocess.TimeoutExpired:
            _kill_proc_group(proc)
            try:
                proc.communicate(timeout=2)
            except Exception:
                pass
            STATS["obscura_err"] += 1
            if self._obs_err_logged < 3:
                self._obs_err_logged += 1
                _log(f"[browser] obscura timeout ({eff_to}s)")
            return None, "", "obscura_timeout"
        except Exception as e:
            _kill_proc_group(proc)
            STATS["obscura_err"] += 1
            if isinstance(e, OSError):
                self.obscura_ready = False
            if self._obs_err_logged < 3:
                self._obs_err_logged += 1
                _log(f"[browser] obscura error ({type(e).__name__})")
            return None, "", "obscura_err"

    def _ensure_pw(self):
        if self.browser is not None:
            return True
        if not self.pw_enabled or self.pw_broken:
            return False
        from playwright.sync_api import sync_playwright
        self.pw_cm = sync_playwright().start()
        self.browser = self.pw_cm.chromium.launch(
            headless=True, args=["--no-sandbox", "--disable-dev-shm-usage", "--disable-gpu"]
        )
        _log("[browser] playwright chromium aktif")
        return True

    def _run_pw(self, url, ua, lang, deadline, block_images=False):
        if not self.pw_enabled or self.pw_broken or self.pw_uses >= self.pw_max:
            return None, "", "skip"
        rem = deadline - time.time()
        if rem <= 4:
            return None, "", "deadline"
        eff_to = max(5, min(self.pw_timeout, int(rem) - 1))
        eff_ms = eff_to * 1000
        self.pw_uses += 1
        vp_w, vp_h = random.choice(self.viewports)
        locale = lang.split(",")[0].split(";")[0].strip() or "en-US"
        use_alarm = _use_sigalarm()
        old_handler = None
        ctx = None
        timed_out = False
        try:
            if use_alarm:
                old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
                signal.alarm(eff_to + 6)
            if not self._ensure_pw():
                return None, "", "skip"
            ctx = self.browser.new_context(
                user_agent=ua, locale=locale,
                viewport={"width": vp_w, "height": vp_h},
                extra_http_headers={"Accept-Language": lang},
            )
            page = ctx.new_page()
            blocked = set(self.block_resources) | ({"image"} if block_images else set())
            if blocked:
                page.route("**/*", lambda rt: rt.abort() if rt.request.resource_type in blocked else rt.continue_())
            resp = page.goto(url, wait_until=self.pw_wait_until, timeout=eff_ms)
            if self.pw_settle_ms > 0:
                rem_ms = max(0, int((deadline - time.time()) * 1000) - 500)
                page.wait_for_timeout(min(self.pw_settle_ms, rem_ms))
            body = page.content()[:RUN["max_body_bytes"]]
            STATS["pw_ok"] += 1
            return (resp.status if resp else 200), body, "ok_pw"
        except _DeadlineTimeout:
            timed_out = True
            self.pw_broken = True
            self.browser = None
            self.pw_cm = None
            STATS["pw_err"] += 1
            _log(f"[browser] playwright watchdog timeout ({eff_to}s); nonaktif")
            return None, "", "pw_timeout"
        except Exception as e:
            if self.browser is None:
                self.pw_broken = True
            STATS["pw_err"] += 1
            if self._pw_err_logged < 3:
                self._pw_err_logged += 1
                _log(f"[browser] playwright error ({type(e).__name__})")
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

    def fetch(self, url, deadline, block_images=False, min_bytes=0):
        ua, lang = _pick_ua_lang()
        st, body, rsn = self._run_obscura(url, ua, deadline)
        if st == 200 and body and not _looks_like_captcha(body) and len(body) >= min_bytes:
            return st, body, rsn
        if rsn == "deadline":
            return None, "", "deadline"
        return self._run_pw(url, ua, lang, deadline, block_images=block_images)

    def close(self):
        if self.pw_broken:
            return
        for obj, fn in ((self.browser, "close"), (self.pw_cm, "stop")):
            if obj is not None:
                try:
                    getattr(obj, fn)()
                except Exception:
                    pass

_BROWSER = _BrowserFetcher()

def _fmt_tpl(tpl, q, page, step):
    return tpl.format_map(_SafeDict(
        q=quote_plus(q), page=page, page1=page + 1,
        offset=page * step, offset1=page * step + 1,
        p=page, p20=page * 20 + 1, p30=page * 30,
    ))

def _make_engine(name, tpl, step):
    p = _safe_urlparse(_fmt_tpl(tpl, "test", 0, step))
    return {
        "name": name, "tpl": tpl, "step": step,
        "paginated": bool(_PAG_RE.search(tpl)),
        "host": p.netloc.lower() if p and p.netloc else "unknown",
        "ok": 0, "empty": 0, "robots": 0, "http_blk": 0, "captcha": 0, "err": 0,
        "browser_ok": 0, "c_blk": 0, "c_cap": 0, "c_err": 0, "c_empty": 0,
        "tripped": False, "trip_reason": "",
    }

def _load_engines():
    tmpls = ENG_CFG.get("templates")
    page_steps = ENG_CFG.get("page_steps", {})
    default_step = int(ENG_CFG.get("offset_step", RUN.get("engine_page_step", 10)))
    disabled = set(ENG_CFG.get("disabled", []))
    enabled = ENG_CFG.get("enabled")
    order = ENG_CFG.get("order", [])
    if isinstance(tmpls, dict) and tmpls:
        names = [n for n in order if n in tmpls] + [n for n in tmpls if n not in order]
        return [
            _make_engine(n, tmpls[n], int(page_steps.get(n, default_step)))
            for n in names if n not in disabled and (not enabled or n in enabled)
        ]
    return [_make_engine(f"engine_{i}", tpl, default_step) for i, tpl in enumerate(SEEDS.get("engines", []))]

def links(base, body):
    out = []
    for m in re.finditer(r'href=["\']([^"\']+)["\']', body, re.I):
        u = urljoin(base, html.unescape(m.group(1)))
        if u.startswith(("http://", "https://")):
            out.append(u.split("#")[0])
    return out

def _extract_serp_links(url, body):
    found = [unquote(html.unescape(x)) for x in re.findall(r'uddg=([^&"]+)', body)]
    found += [unquote(html.unescape(x)) for x in re.findall(r'/RU=([^/"]+)/RK=', body)]
    found += [
        html.unescape(x.strip())
        for x in re.findall(r'<link>\s*(?:<!\[CDATA\[)?(https?://[^<\]]+?)(?:\]\]>)?\s*</link>', body, re.I)
    ]
    found += links(url, body)
    return found

def _seed_hosts():
    hosts = set()
    for seed in SEEDS.get("stores", []):
        p = _safe_urlparse(seed)
        if p and p.netloc:
            hosts.add(p.netloc.lower().removeprefix("www."))
    return hosts

def _collect_seed_candidates(seed_deadline, max_cap):
    stores = SEEDS.get("stores", [])
    collected = []
    _log(f"[phase] seed start ({len(stores)} stores, cap={max_cap})")
    for idx, seed in enumerate(stores, 1):
        if time.time() >= seed_deadline or len(collected) >= max_cap:
            _log(f"[phase] seed stop awal di {idx - 1}/{len(stores)}")
            break
        sp = _safe_urlparse(seed)
        seed_host = sp.netloc.lower().removeprefix("www.") if sp else ""
        queue, visited, followed, seed_found = [seed], set(), 0, 0
        first_status, first_reason = "-", "-"
        while queue and time.time() < seed_deadline and len(collected) < max_cap:
            cur = queue.pop(0)
            if cur in visited:
                continue
            visited.add(cur)
            status, body, reason = fetch_ex(
                cur, accept_types=("html", "xhtml"), deadline=seed_deadline, check_robots=RESPECT_STORE_ROBOTS
            )
            if first_status == "-":
                first_status, first_reason = str(status), reason
            if status != 200 or not body:
                continue
            for link in parse(cur, body).links:
                u, ctx = link["url"], (link["text"] + " " + link["url"]).lower()
                p = _safe_urlparse(u)
                if not p or p.scheme not in ("http", "https") or not p.netloc:
                    continue
                host = p.netloc.lower().removeprefix("www.")
                if host != seed_host:
                    if any(k in ctx for k in SEED_KWS):
                        collected.append(u)
                        seed_found += 1
                elif followed < RUN["max_seed_follow_pages"]:
                    lu = u.lower()
                    if u not in visited and u not in queue and not lu.endswith((".css", ".js", ".png", ".jpg", ".webp", ".svg")):
                        if any(k in ctx for k in SEED_FOLLOW_KWS):
                            queue.append(u)
                            followed += 1
        _log(f"[seed] {idx}/{len(stores)} status={first_status} reason={first_reason} links={seed_found}")
    _log(f"[phase] seed done (raw_links={len(collected)})")
    return collected

def _normalize_candidate(u, skip_domains, skip_subs, skip_seed_hosts):
    p = _safe_urlparse(u)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return None, None, "drop_invalid"
    host = p.netloc.lower().removeprefix("www.")
    if any(host == d or host.endswith("." + d) for d in skip_domains):
        return None, None, "drop_skip_domain"
    if any(x in host for x in skip_subs):
        return None, None, "drop_skip_sub"
    if host in skip_seed_hosts:
        return None, None, "drop_seed"
    etsy = re.search(r'etsy\.com/shop/([A-Za-z0-9_-]+)', u, re.I)
    if etsy:
        slug = etsy.group(1)
        return f"etsy.com/shop/{slug.lower()}", f"https://www.etsy.com/shop/{slug}", ""
    return host, f"https://{host}/", ""

def _trip_engine(st, reason):
    if not st["tripped"]:
        st["tripped"] = True
        st["trip_reason"] = reason
        _log(
            f"[engine] {st['name']} ({st['host']}) TRIPPED reason={reason} "
            f"(ok={st['ok']} brw={st['browser_ok']} rob={st['robots']} http={st['http_blk']} cap={st['captcha']} err={st['err']})"
        )

def discover(seen_hashes, engine_state):
    seen_session = set()
    skip_domains = [d.lower() for d in DISC["skip_domains"]]
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()
    eng_hosts = {st["host"].removeprefix("www.") for st in engine_state if st["host"] != "unknown"}
    skip_domains_all = list(set(skip_domains) | eng_hosts)

    def _emit_batch(urls, is_seed=False):
        raw_valid, emitted = 0, []
        for raw_u in urls:
            key, target_url, drop_rsn = _normalize_candidate(raw_u, skip_domains_all, skip_subs, skip_seed_hosts)
            if not key:
                STATS[drop_rsn] += 1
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

    seed_budget = min(RUN["seed_max_seconds"], max(15.0, (SOFT_DEADLINE - START_TS) * RUN["seed_budget_fraction"]))
    seed_raw = _collect_seed_candidates(min(SOFT_DEADLINE, time.time() + seed_budget), max(MAX_STORES * 3, 20))
    _, seed_emitted = _emit_batch(seed_raw, is_seed=True)
    _log(
        f"[phase] seed yield={len(seed_emitted)} "
        f"drop=dom:{STATS['drop_skip_domain']},sub:{STATS['drop_skip_sub']},seed:{STATS['drop_seed']},inv:{STATS['drop_invalid']}"
    )
    for item in seed_emitted:
        yield item

    queries = DISC["queries"]
    dead_q_e, host_blk, host_tripped = set(), Counter(), set()
    max_blk = RUN["engine_max_consecutive_blocks"]
    max_cap = RUN["engine_max_consecutive_captcha"]
    max_err = RUN["engine_max_consecutive_errors"]
    max_emp = RUN["engine_max_consecutive_empty"]
    max_host_blk = int(RUN.get("engine_host_max_consecutive_blocks", 4))

    _log(f"[phase] queries start ({len(queries)} queries x {RUN['pages_per_query']} pages x {len(engine_state)} engines)")
    for page in range(RUN["pages_per_query"]):
        if time.time() >= SOFT_DEADLINE:
            return
        if all(st["tripped"] or st["host"] in host_tripped for st in engine_state):
            _log("[phase] semua engine/host sudah trip circuit-breaker; akhiri fase query")
            return
        for q_idx, q in enumerate(queries):
            if time.time() >= SOFT_DEADLINE:
                return
            for eng_idx, st in enumerate(engine_state):
                if time.time() >= SOFT_DEADLINE:
                    return
                if st["tripped"] or st["host"] in host_tripped or (q_idx, eng_idx) in dead_q_e:
                    continue
                if page > 0 and not st["paginated"]:
                    continue
                url = _fmt_tpl(st["tpl"], q, page, st["step"])
                status, body, reason = fetch_ex(
                    url, accept_types=("html", "xhtml", "xml", "rss"),
                    check_robots=RESPECT_ENGINE_ROBOTS, is_engine=True,
                )
                if reason == "deadline":
                    return
                need_browser = reason in ("http_blocked", "challenge_202") or (
                    status == 200 and (not body or _looks_like_captcha(body))
                )
                if need_browser and BROW_FOR_ENGINES and _BROWSER.enabled():
                    bs, bbody, brsn = _BROWSER.fetch(url, SOFT_DEADLINE, block_images=True)
                    if bs == 200 and bbody and not _looks_like_captcha(bbody):
                        status, body, reason = bs, bbody, brsn
                        st["browser_ok"] += 1
                if reason == "robots":
                    st["robots"] += 1; st["c_blk"] += 1; host_blk[st["host"]] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_blk"] >= max_blk:
                        _trip_engine(st, "robots")
                elif reason in ("http_blocked", "challenge_202"):
                    st["http_blk"] += 1; st["c_blk"] += 1; host_blk[st["host"]] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_blk"] >= max_blk:
                        _trip_engine(st, reason if reason == "challenge_202" else f"http_{status}")
                elif reason in ("timeout", "error") or status != 200 or not body:
                    st["err"] += 1; st["c_err"] += 1
                    dead_q_e.add((q_idx, eng_idx))
                    if st["c_err"] >= max_err:
                        _trip_engine(st, reason if reason != "ok" else f"status_{status}")
                else:
                    raw_valid, emitted = _emit_batch(_extract_serp_links(url, body))
                    if raw_valid == 0:
                        dead_q_e.add((q_idx, eng_idx))
                        if _looks_like_captcha(body):
                            STATS["captcha_blocked"] += 1; STATS["fetch_blocked"] += 1
                            st["captcha"] += 1; st["c_cap"] += 1; host_blk[st["host"]] += 1
                            if st["c_cap"] >= max_cap:
                                _trip_engine(st, "captcha")
                        else:
                            st["empty"] += 1; st["c_empty"] += 1
                            if st["c_empty"] >= max_emp:
                                _trip_engine(st, "empty_results")
                    else:
                        st["ok"] += 1
                        st["c_blk"] = st["c_cap"] = st["c_err"] = st["c_empty"] = 0
                        host_blk[st["host"]] = 0
                        for item in emitted:
                            yield item
                if host_blk[st["host"]] >= max_host_blk and st["host"] not in host_tripped:
                    host_tripped.add(st["host"])
                    _log(f"[engine-host] {st['host']} TRIPPED ({host_blk[st['host']]} blokir beruntun)")
                _maybe_progress()

PRICE = re.compile(r'(A\$|C\$|€|£|\$|\b(?:USD|EUR|GBP|AUD|CAD|SGD|NZD|IDR|Rp)\b)\s?([\d][\d.,]*)', re.I)
SYMBOL_TO_CURR = {
    "$": "USD", "usd": "USD", "€": "EUR", "eur": "EUR", "£": "GBP", "gbp": "GBP",
    "a$": "AUD", "aud": "AUD", "c$": "CAD", "cad": "CAD", "sgd": "SGD", "nzd": "NZD",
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
        s = s.replace(".", "").replace(",", ".") if s.rfind(",") > s.rfind(".") else s.replace(",", "")
    elif "," in s:
        s = s.replace(",", ".") if re.fullmatch(r"\d+,\d{2}", s) else s.replace(",", "")
    elif "." in s and re.fullmatch(r"\d{1,3}(?:\.\d{3})+", s):
        s = s.replace(".", "")
    try:
        return float(s)
    except ValueError:
        return None

def _to_usd(amount, currency):
    rate = RATES.get((currency or "USD").upper().strip())
    return round(amount / rate, 2) if (amount is not None and rate and rate > 0) else None

def _clean_email(raw):
    e = re.sub(r'^(?:u003e|%20)+', '', raw.strip().lower().strip(".,;:()<>[]\"'"))
    local, sep, domain = e.partition("@")
    if not sep or not local or "." not in domain:
        return None
    tld = domain.rsplit(".", 1)[-1]
    if not tld.isalpha() or len(tld) < 2 or any(sub in e for sub in IGNORE_EMAILS):
        return None
    return e

def _is_candidate_image(im):
    src = (im.get("src") or "").strip()
    if not src.startswith(("http://", "https://")):
        return False
    return not any(p in (src + " " + (im.get("alt") or "")).lower() for p in SKIP_IMG_PATS)

def analyze(start, snowball_out=None):
    sp = _safe_urlparse(start)
    if not sp:
        return None
    store_deadline = min(SOFT_DEADLINE, time.time() + STORE_MAX_SECONDS)
    base_host = sp.netloc.lower().removeprefix("www.")
    origin = f"{sp.scheme}://{sp.netloc}"
    pages, visited, prod_queue, cat_queue, contact_queue = [], set(), [], [], []
    queued, img_seen, ext_candidates = {start}, set(), []
    prices_usd, jsonld_currencies, text_currencies = [], Counter(), Counter()
    emails, igs, mannequin, human = set(), set(), 0, 0
    detected = {
        "face": 0.0, "hand": 0.0, "person": 0.0, "skin_ratio": 0.0,
        "mannequin_likely": False, "mannequin_hits": 0, "human_strong_hits": 0, "human_soft_hits": 0,
    }
    img_checked, catalog_urls, product_urls = 0, [], []
    has_product_page = has_contact_page = shopify_json_ok = used_browser = img_stopped = False
    max_pages, max_queue = RUN["max_pages_per_store"], RUN["max_queue_size"]
    max_iters = max_pages * 3 + 5

    def _next_url():
        if not pages and start not in visited: return start
        if contact_queue and not has_contact_page and len(pages) >= max_pages - 1: return contact_queue.pop(0)
        if prod_queue and not has_product_page: return prod_queue.pop(0)
        if cat_queue: return cat_queue.pop(0)
        if prod_queue: return prod_queue.pop(0)
        if contact_queue: return contact_queue.pop(0)
        return None

    iters = 0
    while len(pages) < max_pages and iters < max_iters and time.time() < store_deadline:
        iters += 1
        url = _next_url()
        if not url:
            break
        if url in visited:
            continue
        visited.add(url)
        status, body, reason = fetch_ex(
            url, accept_types=("html", "xhtml"), deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS
        )
        if reason != "robots" and not used_browser and BROW_FOR_STORES and _BROWSER.enabled():
            if reason in ("http_blocked", "challenge_202") or (
                status == 200 and (len(body) < MIN_HTML_BYTES or _looks_like_captcha(body))
            ):
                bs, bbody, brsn = _BROWSER.fetch(
                    url, store_deadline, block_images=False, min_bytes=min(400, MIN_HTML_BYTES)
                )
                if bs == 200 and bbody:
                    status, body, reason, used_browser = bs, bbody, brsn, True
        if status != 200 or not body:
            continue
        pages.append(url)
        lu_cur = url.lower()
        has_product_page = has_product_page or any(p in lu_cur for p in PRODUCT_PATS)
        has_contact_page = has_contact_page or any(k in lu_cur for k in CONTACT_KWS)
        dom = parse(url, body)

        page_img = 0
        cands = list(dom.images)
        og_img = (dom.meta.get("image") or dom.meta.get("image:secure_url") or "").strip()
        if og_img:
            cands.insert(0, {"src": urljoin(url, og_img), "alt": "og:image"})
        for im in cands:
            if img_stopped or time.time() >= store_deadline or img_checked >= RUN["max_images_per_store"] or page_img >= RUN["max_images_per_page"]:
                break
            if not _is_candidate_image(im) or im["src"] in img_seen:
                continue
            img_seen.add(im["src"])
            try:
                data = fetch_image(im["src"], deadline=store_deadline)
                if not data:
                    continue
                d = detect(data, min_dim=RUN["min_image_dim"])
                img_checked += 1; page_img += 1
                for k in ("face", "hand", "person", "skin_ratio"):
                    detected[k] = max(detected[k], d[k])
                if d["mannequin_likely"]:
                    detected["mannequin_hits"] += 1
                elif ((d["face"] > 0.6 and d["hand"] > 0.5 and d["person"] > 0.6 and d["skin_ratio"] > 0.05)
                      or (d["hand"] >= 0.7 and d["skin_ratio"] >= 0.25)
                      or (d["face"] >= 0.65 and d["skin_ratio"] >= 0.08)):
                    detected["human_strong_hits"] += 1
                    if EARLY_STOP_HUMAN > 0 and detected["human_strong_hits"] >= EARLY_STOP_HUMAN:
                        img_stopped = True
                        STATS["early_stops"] += 1
                        break
                elif d["face"] > 0.35 or d["hand"] > 0.45 or d["person"] > 0.4:
                    detected["human_soft_hits"] += 1
            except Exception:
                STATS["img_err"] += 1

        alt = " ".join((i["alt"] or "").lower() for i in dom.images)
        human += sum(alt.count(k) for k in HUMAN_ALT_KWS)
        text = " ".join(dom.text)
        for p in products_from_jsonld(dom.jsonld):
            curr = (p.get("currency") or "USD").upper().strip()
            usd = _to_usd(_normalize_number(str(p["price"]), curr), curr) if p.get("price") is not None else None
            if usd is not None:
                prices_usd.append(usd); jsonld_currencies[curr] += 1
            if p.get("url") and p["url"] not in product_urls:
                product_urls.append(p["url"])
        for m in PRICE.finditer(text):
            curr = SYMBOL_TO_CURR.get(m.group(1).lower())
            usd = _to_usd(_normalize_number(m.group(2), curr), curr) if curr else None
            if usd is not None:
                prices_usd.append(usd); text_currencies[curr] += 1
        for raw_e in EMAIL.findall(text):
            ce = _clean_email(raw_e)
            if ce: emails.add(ce)
        for m in IG.finditer(body):
            h = (m.group(1) or m.group(2) or "").strip(".")
            if h and h.lower() not in ("p", "reel", "explore", "accounts", "share", "stories"):
                igs.add("@" + h)
        low = body.lower()
        mannequin += sum(low.count(k) for k in MANNEQUIN_KWS)
        human += sum(low.count(k) for k in HUMAN_BODY_KWS)

        for item in dom.links:
            u = item["url"]
            if u.lower().startswith("mailto:"):
                ce = _clean_email(unquote(u[7:].split("?")[0]))
                if ce: emails.add(ce)
                continue
            lp = _safe_urlparse(u)
            if not lp or lp.scheme not in ("http", "https"):
                continue
            if lp.netloc.lower().removeprefix("www.") != base_host:
                if RUN["enable_snowball"] and len(ext_candidates) < RUN["max_snowball_per_store"]:
                    if any(k in (item["text"] + " " + u).lower() for k in SEED_KWS):
                        ext_candidates.append(u)
                continue
            lu = u.lower()
            if any(x in lu for x in (".css", ".js", ".png", ".jpg", ".jpeg", ".webp", ".svg", "${", "/cdn/")):
                continue
            if any(p in lu for p in PRODUCT_PATS):
                if u not in product_urls: product_urls.append(u)
                if u not in visited and u not in queued and len(prod_queue) < max_queue:
                    prod_queue.append(u); queued.add(u)
            elif any(k in lu for k in CONTACT_KWS):
                if u not in catalog_urls: catalog_urls.append(u)
                if u not in visited and u not in queued and len(contact_queue) < max_queue:
                    contact_queue.append(u); queued.add(u)
            elif any(k in lu for k in CATALOG_KWS):
                if u not in catalog_urls: catalog_urls.append(u)
                if u not in visited and u not in queued and len(cat_queue) < max_queue:
                    cat_queue.append(u); queued.add(u)

    if time.time() >= store_deadline and time.time() < SOFT_DEADLINE:
        STATS["store_timeouts"] += 1
    if not pages:
        return None
    store_currency = jsonld_currencies.most_common(1)[0][0] if jsonld_currencies else (
        text_currencies.most_common(1)[0][0] if text_currencies else "USD"
    )
    if time.time() < store_deadline:
        status, body, _ = fetch_ex(
            origin + "/products.json?limit=50", accept_types=("json",),
            deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS,
        )
        if status == 200 and body:
            try:
                products = json.loads(body).get("products", [])
                shopify_json_ok = isinstance(products, list) and bool(products)
                for p in products:
                    h = (p.get("handle") or "").strip()
                    if h and f"{origin}/products/{h}" not in product_urls:
                        product_urls.append(f"{origin}/products/{h}")
                    for v in p.get("variants", []):
                        if v.get("price") is not None:
                            usd = _to_usd(_normalize_number(str(v["price"]), store_currency), store_currency)
                            if usd is not None: prices_usd.append(usd)
            except Exception:
                pass
    if time.time() < store_deadline:
        status, body, _ = fetch_ex(
            origin + "/sitemap.xml", accept_types=("xml", "rss", "text/plain"),
            deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS,
        )
        if status == 200 and body:
            sub_sitemaps = []
            for u in sitemap_urls(body):
                if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                    product_urls.append(u)
                elif "sitemap_product" in u.lower() and u.lower().endswith(".xml"):
                    sub_sitemaps.append(u)
            if time.time() < store_deadline and RUN["follow_product_sitemap"] and sub_sitemaps and not any(
                any(p in x.lower() for p in PRODUCT_PATS) for x in product_urls
            ):
                s2, s2_body, _ = fetch_ex(
                    sub_sitemaps[0], accept_types=("xml", "rss", "text/plain"),
                    deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS,
                )
                if s2 == 200 and s2_body:
                    for u in sitemap_urls(s2_body):
                        if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                            product_urls.append(u)

    detected["mannequin_likely"] = bool(
        detected["mannequin_hits"] > 0 and detected["human_strong_hits"] == 0 and detected["mannequin_hits"] >= detected["human_soft_hits"]
    )
    prices = sorted(p for p in prices_usd if FILT["price_floor_usd"] <= p <= FILT["price_ceiling_usd"])
    above = [p for p in prices if p >= FILT["min_price_majority"]]
    band = [p for p in prices if FILT["price_band_low"] <= p <= FILT["price_band_high"]]
    score = (
        (3 if prices and len(above) / len(prices) >= 0.5 else 0)
        + (2 if band else 0)
        + (2 if emails or igs else 0)
        + (2 if mannequin > 0 else 0)
        - (3 if human > 2 else 0)
        + (1 if product_urls else 0)
    )
    if detected["human_strong_hits"] > 0:
        score -= 6
    elif detected["human_soft_hits"] > 0 and detected["mannequin_hits"] < detected["human_soft_hits"]:
        score -= 2
    if snowball_out is not None and RUN["enable_snowball"] and score >= FILT["snowball_min_score"]:
        snowball_out.extend(ext_candidates)

    return {
        "store": sp.netloc, "start_url": start, "pages": pages,
        "catalog_urls": catalog_urls[:8], "product_urls": product_urls[:12],
        "price_count": len(prices), "price_min": prices[0] if prices else None, "price_max": prices[-1] if prices else None,
        "pct_above_150": round(len(above) / len(prices), 2) if prices else 0,
        "band_200_700_count": len(band), "currency_hint": store_currency,
        "has_contact_page": has_contact_page, "shopify_json_ok": shopify_json_ok,
        "emails": sorted(emails)[:5], "instagram": sorted(igs)[:5],
        "mannequin_signals": mannequin, "human_signals": human,
        "detected": detected, "images_checked": img_checked, "score": score, "ts": int(time.time()),
    }

def main():
    n = 0
    seen_hashes = _load_seen(SEEN_FILE)
    snowball_queue, snowball_seen = deque(), set()
    skip_domains = [d.lower() for d in DISC["skip_domains"]]
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()
    engine_state = _load_engines()

    def _enqueue_snowball(raw_urls):
        for raw_u in raw_urls:
            if len(snowball_queue) >= RUN["max_snowball_queue"]:
                return
            key, target_url, _ = _normalize_candidate(raw_u, skip_domains, skip_subs, skip_seed_hosts)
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
        t0, sb_found = time.time(), []
        STATS["tried"] += 1
        try:
            row = analyze(start, snowball_out=sb_found)
        except Exception as e:
            STATS["errors"] += 1
            STATS["skipped_fail"] += 1
            _log(f"[error] analyze #{STATS['tried']} ({type(e).__name__})")
            _maybe_progress()
            return
        if not row:
            STATS["skipped_fail"] += 1
            _maybe_progress()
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
        _log(
            f"[store] #{n} src={'sb' if from_snowball else 'disc'} score={row['score']} "
            f"prices={row['price_count']} imgs={row['images_checked']} man={d['mannequin_hits']} "
            f"h_strong={d['human_strong_hits']} contact={1 if (row['emails'] or row['instagram']) else 0} "
            f"dt={int(time.time() - t0)}s"
        )
        _maybe_progress()

    _log(
        f"[start] max_stores={MAX_STORES} min={round(RUN_SECONDS / 60, 1)} eng={len(engine_state)} "
        f"ua={len(UA_POOL)} seen={len(seen_hashes)} salt={'on' if DEDUP_SALT else 'off'} "
        f"rob_e={int(RESPECT_ENGINE_ROBOTS)} rob_s={int(RESPECT_STORE_ROBOTS)} store_cap={STORE_MAX_SECONDS}s"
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
        _BROWSER.close()
        try:
            _save_seen(SEEN_FILE, seen_hashes, RUN["max_seen_entries"])
        except Exception as e:
            _log(f"[error] gagal menyimpan state deduplikasi: {type(e).__name__}")
        STATS["analyzed"] = n
        STATS["engines"] = [
            {k: st[k] for k in ("name", "host", "ok", "browser_ok", "empty", "robots", "http_blk", "captcha", "err", "tripped", "trip_reason")}
            for st in engine_state
            if st["tripped"] or sum(st[k] for k in ("ok", "browser_ok", "empty", "robots", "http_blk", "captcha", "err")) > 0
        ]
        _maybe_progress(force=True)
        _log(json.dumps({"stats": STATS}))
        OUT.write(json.dumps({"summary": True, "stores": n, "stats": STATS, "ts": int(time.time())}) + "\n")
        OUT.close()

if __name__ == "__main__":
    main()
    
