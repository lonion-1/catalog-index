#!/usr/bin/env python3
"""Polite catalog index crawler (Python 3.14+):
image_queue (queue.jsonl) -> seed -> text-search hit-and-run
HTTP stdlib -> Obscura (Rust) -> Playwright Chromium."""
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote_plus, unquote, urljoin, urlparse
import gzip
import hashlib
import html
import io
import json
import math
import os
import random
import re
import shutil
import signal
import subprocess
import threading
import time
import tomllib
import urllib.error
import urllib.request
import urllib.robotparser

from detect import detect
from dom import parse, products_from_jsonld, sitemap_urls

DEFAULT_UA = "CatalogIndex/1.0 (polite catalog indexer)"
CFG = tomllib.loads(Path(os.environ.get("CONFIG", "config.toml")).read_text(encoding="utf-8"))
RUN = CFG["run"]
HTTP = CFG.get("http", {})
FILT = CFG["filter"]
DISC = CFG["discovery"]
SEEDS = CFG.get("seeds", {})
ENG_CFG = CFG.get("engines", {})
BROW = CFG.get("browser", {})
IQ = CFG.get("image_queue", {})
RATES = {k.upper(): float(v) for k, v in CFG.get("currency_rates", {"USD": 1.0}).items()}

START_TS = time.time()
RUN_SECONDS = max(1, int(float(os.environ.get("MINUTES") or RUN["minutes"]) * 60))
DEADLINE = START_TS + RUN_SECONDS
SOFT_DEADLINE = DEADLINE - min(float(RUN.get("deadline_margin_seconds", 25)), RUN_SECONDS * 0.1)
MAX_STORES = int(os.environ.get("MAX_STORES") or RUN["max_stores"])
SEEN_PATH = Path(os.environ.get("SEEN_FILE") or RUN["seen_file"])
OUT_PATH = Path(os.environ.get("OUT", "out.jsonl"))
QUEUE_PATH = Path(os.environ.get("QUEUE_IN") or os.environ.get("QUEUE_OUT") or IQ.get("output_file", "queue.jsonl"))
USE_QUEUE = os.environ.get("USE_IMAGE_QUEUE", "1").strip().lower() not in ("0", "false", "no")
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

IGNORE_EMAILS = tuple(s.lower() for s in FILT["ignore_email_substrings"])
SKIP_IMG_PATS = tuple(s.lower() for s in FILT["skip_image_patterns"])
CONTACT_KWS = tuple(s.lower() for s in FILT["contact_keywords"])
CATALOG_KWS = tuple(s.lower() for s in FILT["catalog_keywords"])
PRODUCT_PATS = tuple(s.lower() for s in FILT["product_url_patterns"])
MANNEQUIN_KWS = tuple(s.lower() for s in FILT["mannequin_keywords"])
HUMAN_BODY_KWS = tuple(s.lower() for s in FILT["human_body_keywords"])
HUMAN_ALT_KWS = tuple(s.lower() for s in FILT["human_alt_keywords"])
CAPTCHA_PATS = tuple(s.lower() for s in DISC["captcha_patterns"])
SOFT_BLOCK_PATS = tuple(s.lower() for s in (DISC.get("soft_block_patterns") or IQ.get("soft_block_patterns") or []))
EMPTY_PATS = tuple(s.lower() for s in (DISC.get("empty_patterns") or IQ.get("empty_patterns") or []))
SEED_KWS = tuple(k.lower() for k in SEEDS.get("seed_keywords", []))
SEED_FOLLOW_KWS = tuple(k.lower() for k in SEEDS.get("seed_follow_keywords", []))

_PAG_RE = re.compile(r"\{(?:page|page1|offset|offset1|p|p20|p30)\}")
_ETSY_SHOP_RE = re.compile(r"etsy\.com/shop/([A-Za-z0-9_-]+)", re.I)
_ASSET_SKIP = (".css", ".js", ".png", ".jpg", ".jpeg", ".webp", ".svg", "${", "/cdn/")
PRICE = re.compile(r"(A\$|C\$|€|£|\$|\b(?:USD|EUR|GBP|AUD|CAD|SGD|NZD|IDR|Rp)\b)\s?([\d][\d.,]*)", re.I)
SYMBOL_TO_CURR = {
    "$": "USD", "usd": "USD", "€": "EUR", "eur": "EUR", "£": "GBP", "gbp": "GBP",
    "a$": "AUD", "aud": "AUD", "c$": "CAD", "cad": "CAD", "sgd": "SGD", "nzd": "NZD",
    "rp": "IDR", "idr": "IDR",
}
EMAIL = re.compile(r"[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,24}")
IG = re.compile(r"instagram\.com/([\w.]+)|@([\w.]{3,30})\s+(?:on\s+)?(?:instagram|ig)\b", re.I)

_robots: dict[str, object] = {}
_last_progress_ts = START_TS
_detector_dead = False

STATS: dict[str, object] = {
    "queue_loaded": 0, "queue_analyzed": 0,
    "discovered": 0, "seed_candidates": 0, "skipped_seen": 0,
    "tried": 0, "skipped_fail": 0, "analyzed": 0, "store_timeouts": 0, "early_stops": 0,
    "drop_invalid": 0, "drop_skip_domain": 0, "drop_skip_sub": 0, "drop_skip_url": 0, "drop_seed": 0,
    "ok_new": 0, "ok_filtered": 0, "empty_200": 0, "soft_block_200": 0, "passes": 0,
    "fetch_ok": 0, "fetch_blocked": 0, "robots_blocked": 0, "robots_err": 0,
    "http_blocked": 0, "challenge_202": 0, "captcha_blocked": 0,
    "fetch_timeout": 0, "fetch_err": 0,
    "obscura_ok": 0, "obscura_err": 0, "pw_ok": 0, "pw_err": 0,
    "img_ok": 0, "img_err": 0, "detector_dead": 0,
    "snowball_queued": 0, "snowball_analyzed": 0, "errors": 0,
}


class _DeadlineTimeout(TimeoutError):
    pass


class _SafeDict(dict):
    def __missing__(self, key: str) -> str:
        return ""


@dataclass(slots=True)
class EngineState:
    name: str
    tpl: str
    step: int
    paginated: bool
    host: str
    max_q: int
    ok_new: int = 0
    ok_filtered: int = 0
    empty_200: int = 0
    soft_block_200: int = 0
    captcha_200: int = 0
    robots: int = 0
    http_blk: int = 0
    err: int = 0
    browser_ok: int = 0
    c_blk: int = 0
    c_cap: int = 0
    c_err: int = 0
    c_empty: int = 0
    c_fail: int = 0
    pass_used: int = 0
    total_used: int = 0
    tripped: bool = False
    trip_reason: str = ""

    def format_url(self, q: str, page: int) -> str:
        return self.tpl.format_map(_SafeDict(
            q=quote_plus(q), q_raw=q, page=page, page1=page + 1,
            offset=page * self.step, offset1=page * self.step + 1,
            p=page, p20=page * 20 + 1, p30=page * 30,
        ))

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name, "host": self.host,
            "ok": self.ok_new + self.ok_filtered,
            "ok_new": self.ok_new, "ok_filtered": self.ok_filtered,
            "browser_ok": self.browser_ok, "empty_200": self.empty_200,
            "soft_block_200": self.soft_block_200, "captcha_200": self.captcha_200,
            "robots": self.robots, "http_blk": self.http_blk, "err": self.err,
            "total_used": self.total_used, "tripped": self.tripped, "trip_reason": self.trip_reason,
        }


@dataclass(slots=True)
class QueueItem:
    key_hash: str
    target_url: str
    sample_pages: list[str]
    meta: dict[str, object]


def _alarm_handler(signum, frame) -> None:
    raise _DeadlineTimeout("batas wall-clock tercapai")


def _log(msg: str) -> None:
    print(msg, flush=True)


def _use_sigalarm() -> bool:
    return hasattr(signal, "SIGALRM") and threading.current_thread() is threading.main_thread()


def _parse_viewports(raw) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for v in raw or []:
        if isinstance(v, dict) and v.get("width") and v.get("height"):
            out.append((int(v["width"]), int(v["height"])))
        elif isinstance(v, (list, tuple)) and len(v) >= 2:
            out.append((int(v[0]), int(v[1])))
    return out or [(1366, 768)]


def _pick_ua_lang() -> tuple[str, str]:
    return random.choice(UA_POOL), random.choice(LANG_POOL)


def _maybe_progress(force: bool = False) -> None:
    global _last_progress_ts
    now = time.time()
    if not force and (now - _last_progress_ts) < int(RUN.get("progress_every_seconds", 60)):
        return
    _last_progress_ts = now
    _log(
        f"[progress] t={int(now - START_TS)}s q={STATS['queue_analyzed']}/{STATS['queue_loaded']} "
        f"disc={STATS['discovered']} seen={STATS['skipped_seen']} try={STATS['tried']} an={STATS['analyzed']} "
        f"fail={STATS['skipped_fail']} sto={STATS['store_timeouts']} "
        f"serp={STATS['ok_new']}/{STATS['ok_filtered']}/e{STATS['empty_200']}/sb{STATS['soft_block_200']} "
        f"blk={STATS['fetch_blocked']}(rob={STATS['robots_blocked']}/{STATS['robots_err']} "
        f"http={STATS['http_blocked']} c202={STATS['challenge_202']} cap={STATS['captcha_blocked']}) "
        f"brw=obs:{STATS['obscura_ok']}/{STATS['obscura_err']},pw:{STATS['pw_ok']}/{STATS['pw_err']} "
        f"img={STATS['img_ok']}/{STATS['img_err']} es={STATS['early_stops']}"
    )


def _sleep_until(seconds: float, deadline: float) -> None:
    if seconds > 0 and (rem := deadline - time.time()) > 0:
        time.sleep(min(seconds, rem))


def _decode_body(raw_bytes: bytes, headers, max_bytes: int) -> str:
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


def _http_read(req: urllib.request.Request, timeout: float, max_bytes: int, deadline: float | None = None, accept_check=None):
    eff_dl = DEADLINE if deadline is None else min(DEADLINE, deadline)
    if (rem := eff_dl - time.time()) <= 0:
        raise _DeadlineTimeout("deadline tercapai")
    eff_to = max(1, min(math.ceil(timeout), math.ceil(rem)))
    use_alarm = _use_sigalarm()
    old_handler = None
    req_dl = time.monotonic() + eff_to + 1.0
    try:
        if use_alarm:
            old_handler = signal.signal(signal.SIGALRM, _alarm_handler)
            signal.alarm(eff_to + 2)
        with urllib.request.urlopen(req, timeout=eff_to) as r:
            if accept_check is not None and not accept_check(r.headers):
                return r.status, r.headers, b"", False
            chunks, total = [], 0
            while total < max_bytes:
                if time.monotonic() > req_dl or time.time() >= eff_dl:
                    break
                if not (chunk := r.read(min(32768, max_bytes - total))):
                    break
                chunks.append(chunk)
                total += len(chunk)
            return r.status, r.headers, b"".join(chunks), True
    finally:
        if use_alarm:
            signal.alarm(0)
            if old_handler is not None:
                signal.signal(signal.SIGALRM, old_handler)


def _hash_key(key: str) -> str:
    return hashlib.sha256(f"{DEDUP_SALT}:{key.lower()}".encode("utf-8")).hexdigest()


def _load_seen(path: Path) -> dict[str, None]:
    if not path.exists():
        return {}
    out: dict[str, None] = {}
    try:
        with path.open("r", encoding="utf-8") as f:
            for line in f:
                if len(h := line.strip().lower()) == 64:
                    out[h] = None
    except OSError:
        pass
    return out


def _save_seen(path: Path, seen_dict: dict[str, None], limit: int) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.tmp")
    tmp.write_text("\n".join(list(seen_dict.keys())[-limit:]) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _safe_urlparse(url: str):
    try:
        return urlparse(url)
    except ValueError:
        return None


def _looks_like_captcha(body: str) -> bool:
    low = body.lower()
    return any(p in low for p in CAPTCHA_PATS)


def _looks_like_soft_block(body: str) -> bool:
    low = body.lower()
    return bool(SOFT_BLOCK_PATS) and any(p in low for p in SOFT_BLOCK_PATS)


def _allowed(url: str, deadline: float | None = None) -> bool:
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
            _, hdrs, raw, _ = _http_read(req, RUN["robots_timeout_seconds"], 100_000, deadline=deadline)
            rp.parse(_decode_body(raw, hdrs, 100_000).splitlines())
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
    if entry == "DENY" or (isinstance(entry, urllib.robotparser.RobotFileParser) and not entry.can_fetch(DEFAULT_UA, url)):
        STATS["robots_blocked"] += 1
        STATS["fetch_blocked"] += 1
        return False
    return True


def _build_headers(accept_hdr: str, is_engine: bool = False) -> dict[str, str]:
    ua, lang = _pick_ua_lang()
    hdrs = {"User-Agent": ua, "Accept-Language": lang, "Accept": accept_hdr}
    if is_engine or ua.startswith("Mozilla/"):
        hdrs["Upgrade-Insecure-Requests"] = "1"
    return hdrs


def fetch_ex(url: str, accept_types=("html", "xhtml", "json", "xml", "rss"), deadline: float | None = None, check_robots: bool = True, is_engine: bool = False):
    eff_dl = SOFT_DEADLINE if deadline is None else min(SOFT_DEADLINE, deadline)
    if time.time() >= eff_dl:
        return None, "", "deadline"
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None, "", "invalid_url"
    if check_robots and not _allowed(url, deadline=eff_dl):
        return None, "", "robots"
    _sleep_until(RUN.get("engine_delay_seconds", RUN["delay_seconds"]) if is_engine else RUN["delay_seconds"], eff_dl)
    if time.time() >= eff_dl:
        return None, "", "deadline"
    req = urllib.request.Request(
        url,
        headers=_build_headers("text/html,application/xhtml+xml,application/xml,application/json;q=0.9,*/*;q=0.8", is_engine),
    )

    def _ct_ok(hdrs) -> bool:
        ct = (hdrs.get("Content-Type") or "").lower().split(";")[0].strip()
        return (not ct) or (not accept_types) or any(t in ct for t in accept_types)

    try:
        status, hdrs, raw, accepted = _http_read(req, RUN["timeout_seconds"], RUN["max_body_bytes"], deadline=eff_dl, accept_check=_ct_ok)
        if status == 202:
            STATS["challenge_202"] += 1
            STATS["fetch_blocked"] += 1
            return status, _decode_body(raw, hdrs, RUN["max_body_bytes"]), "challenge_202"
        STATS["fetch_ok"] += 1
        return (status, "", "filtered_ct") if not accepted else (status, _decode_body(raw, hdrs, RUN["max_body_bytes"]), "ok")
    except Exception as e:
        code = getattr(e, "code", None)
        if code in (401, 403, 429):
            STATS["http_blocked"] += 1
            STATS["fetch_blocked"] += 1
            return code, "", "http_blocked"
        if isinstance(e, (TimeoutError, _DeadlineTimeout)) or isinstance(getattr(e, "reason", None), (TimeoutError, _DeadlineTimeout)):
            STATS["fetch_timeout"] += 1
            return code, "", "timeout"
        STATS["fetch_err"] += 1
        return code, "", "error"


def fetch_image(url: str, deadline: float | None = None) -> bytes | None:
    eff_dl = SOFT_DEADLINE if deadline is None else min(SOFT_DEADLINE, deadline)
    if time.time() >= eff_dl:
        return None
    parsed = _safe_urlparse(url)
    if not parsed or parsed.scheme not in ("http", "https") or not parsed.netloc:
        return None
    if RESPECT_STORE_ROBOTS and not _allowed(url, deadline=eff_dl):
        return None
    _sleep_until(RUN["image_delay_seconds"], eff_dl)
    if time.time() >= eff_dl:
        return None
    req = urllib.request.Request(url, headers=_build_headers("image/avif,image/webp,image/apng,image/*,*/*;q=0.8"))
    try:
        _, _, raw, ok = _http_read(
            req, RUN["timeout_seconds"], RUN["max_image_bytes"], deadline=eff_dl,
            accept_check=lambda h: not (ct := (h.get("Content-Type") or "").lower().split(";")[0].strip()) or ct.startswith("image/"),
        )
        if not ok or not raw:
            return None
        STATS["img_ok"] += 1
        return raw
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


def _kill_proc_group(proc) -> None:
    if proc is None:
        return
    try:
        os.killpg(proc.pid, signal.SIGKILL) if hasattr(os, "killpg") else proc.kill()
    except (ProcessLookupError, PermissionError, OSError):
        pass


class _BrowserFetcher:
    def __init__(self) -> None:
        self.obscura_enabled = bool(RUN.get("use_obscura_fallback", bool(BROW.get("obscura_cmd"))))
        self.obscura_cmd = list(BROW.get("obscura_cmd") or [])
        self.obscura_bin = (os.environ.get("OBSCURA_BIN") or RUN.get("obscura_bin") or BROW.get("obscura_bin") or "").strip()
        self.obscura_path: str | None = None
        self.obscura_ready: bool | None = None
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
        self.pw_cm = self.browser = None
        self._pw_err_logged = 0
        self.viewports = _parse_viewports(HTTP.get("viewports") or BROW.get("viewports"))
        self.block_resources = set(BROW.get("block_resources") or ["media", "font"])

    def enabled(self) -> bool:
        return (
            (self.obscura_enabled and self.obscura_ready is not False and self.obscura_uses < self.obscura_max)
            or (self.pw_enabled and not self.pw_broken and self.pw_uses < self.pw_max)
        )

    def _init_obscura(self) -> bool:
        if self.obscura_ready is not None:
            return self.obscura_ready
        exe = self.obscura_cmd[0] if self.obscura_cmd else self.obscura_bin
        resolved = os.path.abspath(exe) if (exe and os.path.isfile(exe) and os.access(exe, os.X_OK)) else (shutil.which(exe) if exe else None)
        if not resolved:
            self.obscura_ready = False
            _log(f"[browser] obscura tidak ditemukan/executable ({exe or '-'}); nonaktif")
            return False
        self.obscura_path = resolved
        vp = Path(resolved).with_name("variant")
        if vp.is_file():
            try:
                self.obscura_stealth_ok = vp.read_text(encoding="utf-8").strip().lower() == "stealth"
            except OSError:
                self.obscura_stealth_ok = False
        self.obscura_ready = True
        _log(f"[browser] obscura aktif (stealth={int(self.obscura_stealth_cfg and self.obscura_stealth_ok)} wu={self.obscura_wait_until})")
        return True

    def _run_obscura(self, url: str, ua: str, deadline: float):
        if not self.obscura_enabled or self.obscura_uses >= self.obscura_max or not self._init_obscura():
            return None, "", "skip"
        if (rem := deadline - time.time()) <= 3:
            return None, "", "deadline"
        eff_to = max(4, min(self.obscura_timeout, int(rem) - 1))
        if self.obscura_cmd:
            cmd = [a.format_map(_SafeDict(url=url, ua=ua, timeout=eff_to)) for a in self.obscura_cmd]
        else:
            cmd = [
                self.obscura_path, "fetch", url, "--dump", "html",
                "--wait-until", self.obscura_wait_until, "--timeout", str(eff_to),
                "--wait", str(self.obscura_wait_s), "--quiet",
            ]
            if self.obscura_stealth_cfg and self.obscura_stealth_ok:
                cmd.append("--stealth")
        env = os.environ.copy()
        budget_ms = str(max(3000, (eff_to - 1) * 1000))
        env["OBSCURA_SCRIPT_DEADLINE_MS"] = env["OBSCURA_FETCH_TIMEOUT_MS"] = budget_ms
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
            return None, "", "obscura_err"

    def _run_pw(self, url: str, ua: str, lang: str, deadline: float, block_images: bool = False):
        if not self.pw_enabled or self.pw_broken or self.pw_uses >= self.pw_max:
            return None, "", "skip"
        if (rem := deadline - time.time()) <= 4:
            return None, "", "deadline"
        eff_to = max(5, min(self.pw_timeout, int(rem) - 1))
        self.pw_uses += 1
        vp_w, vp_h = random.choice(self.viewports)
        locale = lang.split(",")[0].split(";")[0].strip() or "en-US"
        use_alarm = _use_sigalarm()
        old_handler = ctx = None
        timed_out = False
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
                _log("[browser] playwright chromium aktif")
            ctx = self.browser.new_context(
                user_agent=ua, locale=locale,
                viewport={"width": vp_w, "height": vp_h},
                extra_http_headers={"Accept-Language": lang},
            )
            page = ctx.new_page()
            blocked = self.block_resources | ({"image"} if block_images else set())
            if blocked:
                page.route("**/*", lambda rt: rt.abort() if rt.request.resource_type in blocked else rt.continue_())
            resp = page.goto(url, wait_until=self.pw_wait_until, timeout=eff_to * 1000)
            if self.pw_settle_ms > 0:
                page.wait_for_timeout(min(self.pw_settle_ms, max(0, int((deadline - time.time()) * 1000) - 500)))
            STATS["pw_ok"] += 1
            return (resp.status if resp else 200), page.content()[:RUN["max_body_bytes"]], "ok_pw"
        except _DeadlineTimeout:
            timed_out = self.pw_broken = True
            self.browser = self.pw_cm = None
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

    def fetch(self, url: str, deadline: float, block_images: bool = False, min_bytes: int = 0):
        ua, lang = _pick_ua_lang()
        st, body, rsn = self._run_obscura(url, ua, deadline)
        if st == 200 and body and not _looks_like_captcha(body) and len(body) >= min_bytes:
            return st, body, rsn
        return (None, "", "deadline") if rsn == "deadline" else self._run_pw(url, ua, lang, deadline, block_images=block_images)

    def close(self) -> None:
        if self.pw_broken:
            return
        for obj, fn in ((self.browser, "close"), (self.pw_cm, "stop")):
            if obj is not None:
                try:
                    getattr(obj, fn)()
                except Exception:
                    pass


_BROWSER = _BrowserFetcher()


def _make_engine(name: str, tpl: str, step: int, max_q: int) -> EngineState:
    p = _safe_urlparse(tpl.format_map(_SafeDict(q="test", q_raw="test", page=0, page1=1, offset=0, offset1=1, p=0, p20=1, p30=0)))
    return EngineState(
        name=name, tpl=tpl, step=step, paginated=bool(_PAG_RE.search(tpl)),
        host=p.netloc.lower() if p and p.netloc else "unknown", max_q=max(1, max_q),
    )


def _load_engines() -> list[EngineState]:
    tmpls = ENG_CFG.get("templates")
    page_steps = ENG_CFG.get("page_steps", {})
    default_step = int(ENG_CFG.get("offset_step", RUN.get("engine_page_step", 10)))
    max_q = int(ENG_CFG.get("max_queries_per_engine", RUN.get("engine_max_queries_per_pass", 3)))
    disabled = set(ENG_CFG.get("disabled", []))
    enabled = set(ENG_CFG.get("enabled") or [])
    order = list(ENG_CFG.get("order", []))
    if isinstance(tmpls, dict) and tmpls:
        names = [n for n in order if n in tmpls] + [n for n in tmpls if n not in order]
        return [
            _make_engine(n, tmpls[n], int(page_steps.get(n, default_step)), max_q)
            for n in names if n not in disabled and (not enabled or n in enabled)
        ]
    return [_make_engine(f"engine_{i}", tpl, default_step, max_q) for i, tpl in enumerate(SEEDS.get("engines", []))]


def _extract_serp_links(url: str, body: str) -> list[str]:
    found = [unquote(html.unescape(x)) for x in re.findall(r'uddg=([^&"]+)', body)]
    found += [unquote(html.unescape(x)) for x in re.findall(r'/RU=([^/"]+)/RK=', body)]
    found += [
        html.unescape(x.strip())
        for x in re.findall(r"<link>\s*(?:<!\[CDATA\[)?(https?://[^<\]]+?)(?:\]\]>)?\s*</link>", body, re.I)
    ]
    for m in re.finditer(r'href=["\']([^"\']+)["\']', body, re.I):
        u = urljoin(url, html.unescape(m.group(1)))
        if u.startswith(("http://", "https://")):
            found.append(u.split("#")[0])
    return found


def _seed_hosts() -> set[str]:
    hosts: set[str] = set()
    for seed in SEEDS.get("stores", []):
        if (p := _safe_urlparse(seed)) and p.netloc:
            hosts.add(p.netloc.lower().removeprefix("www."))
    return hosts


def _normalize_candidate(u: str, skip_domains: list[str], skip_subs: list[str], skip_url_subs: tuple[str, ...], skip_seed_hosts: set[str]):
    p = _safe_urlparse(u)
    if not p or p.scheme not in ("http", "https") or not p.netloc:
        return None, None, "drop_invalid"
    low_u = u.lower().split("#")[0]
    if skip_url_subs and any(sub in low_u for sub in skip_url_subs):
        return None, None, "drop_skip_url"
    host = p.netloc.lower().removeprefix("www.")
    if any(host == d or host.endswith("." + d) for d in skip_domains):
        return None, None, "drop_skip_domain"
    if any(x in host for x in skip_subs):
        return None, None, "drop_skip_sub"
    if host in skip_seed_hosts:
        return None, None, "drop_seed"
    if m := _ETSY_SHOP_RE.search(u):
        slug = m.group(1)
        return f"etsy.com/shop/{slug.lower()}", f"https://www.etsy.com/shop/{slug}", ""
    return host, f"https://{host}/", ""


def _load_queue(path: Path, seen_hashes: dict[str, None], skip_domains: list[str], skip_subs: list[str],
                skip_url_subs: tuple[str, ...], skip_seed_hosts: set[str]) -> list[QueueItem]:
    if not USE_QUEUE or not path.exists():
        return []
    items: list[QueueItem] = []
    local_seen: set[str] = set()
    try:
        with path.open("r", encoding="utf-8") as f:
            for line in f:
                if not (raw := line.strip()):
                    continue
                try:
                    row = json.loads(raw)
                except json.JSONDecodeError:
                    continue
                if not isinstance(row, dict) or row.get("summary"):
                    continue
                target_raw = str(row.get("target_url") or "")
                key, target_url, _ = _normalize_candidate(target_raw, skip_domains, skip_subs, skip_url_subs, skip_seed_hosts)
                if not key or not target_url:
                    continue
                kh = _hash_key(key)
                row_kh = str(row.get("key_hash") or "").lower()
                if kh in seen_hashes or (row_kh and row_kh in seen_hashes) or kh in local_seen:
                    STATS["skipped_seen"] += 1
                    continue
                local_seen.add(kh)
                sp_raw = row.get("sample_pages") or []
                sample_pages = [
                    u for u in (str(x).strip() for x in sp_raw if isinstance(x, str))
                    if u.startswith(("http://", "https://"))
                ][:4]
                meta = {
                    k: row[k]
                    for k in ("queue_score", "best_label", "hits_mannequin", "hits_flatlay", "hits_person", "hits_human", "hits_unclear", "engines")
                    if k in row
                }
                items.append(QueueItem(key_hash=kh, target_url=target_url, sample_pages=sample_pages, meta=meta))
    except OSError as e:
        _log(f"[queue] gagal membaca {path}: {type(e).__name__}")
        return []
    STATS["queue_loaded"] = len(items)
    _log(f"[phase] image_queue loaded={len(items)} dari {path}")
    return items


def _collect_seed_candidates(seed_deadline: float, max_cap: int) -> list[str]:
    stores = SEEDS.get("stores", [])
    collected: list[str] = []
    _log(f"[phase] seed start ({len(stores)} stores, cap={max_cap})")
    for idx, seed in enumerate(stores, 1):
        if time.time() >= seed_deadline or len(collected) >= max_cap:
            break
        sp = _safe_urlparse(seed)
        seed_host = sp.netloc.lower().removeprefix("www.") if sp else ""
        queue, visited, followed, found = [seed], set(), 0, 0
        first_st, first_rsn = "-", "-"
        while queue and time.time() < seed_deadline and len(collected) < max_cap:
            cur = queue.pop(0)
            if cur in visited:
                continue
            visited.add(cur)
            st, body, rsn = fetch_ex(cur, accept_types=("html", "xhtml"), deadline=seed_deadline, check_robots=RESPECT_STORE_ROBOTS)
            if first_st == "-":
                first_st, first_rsn = str(st), rsn
            if st != 200 or not body:
                continue
            for link in parse(cur, body).links:
                u, ctx = link["url"], (link["text"] + " " + link["url"]).lower()
                if not (p := _safe_urlparse(u)) or p.scheme not in ("http", "https") or not p.netloc:
                    continue
                if p.netloc.lower().removeprefix("www.") != seed_host:
                    if any(k in ctx for k in SEED_KWS):
                        collected.append(u)
                        found += 1
                elif followed < RUN["max_seed_follow_pages"] and u not in visited and u not in queue:
                    if not u.lower().endswith((".css", ".js", ".png", ".jpg", ".webp", ".svg")) and any(k in ctx for k in SEED_FOLLOW_KWS):
                        queue.append(u)
                        followed += 1
        _log(f"[seed] {idx}/{len(stores)} status={first_st} reason={first_rsn} links={found}")
    _log(f"[phase] seed done (raw_links={len(collected)})")
    return collected


def _trip_engine(eng: EngineState, reason: str) -> None:
    if not eng.tripped:
        eng.tripped = True
        eng.trip_reason = reason
        _log(
            f"[engine] {eng.name} ({eng.host}) TRIPPED reason={reason} "
            f"(ok_n={eng.ok_new} ok_f={eng.ok_filtered} emp200={eng.empty_200} "
            f"soft200={eng.soft_block_200} cap200={eng.captcha_200} blk={eng.http_blk} err={eng.err})"
        )


def _classify_serp_200(body: str, raw_valid: int, emitted_count: int) -> str:
    if raw_valid > 0:
        return "ok_new" if emitted_count > 0 else "ok_filtered"
    if _looks_like_captcha(body):
        return "captcha_200"
    if _looks_like_soft_block(body):
        return "soft_block_200"
    return "empty_200"


def discover(seen_hashes: dict[str, None], engine_state: list[EngineState],
             skip_domains_all: list[str], skip_subs: list[str], skip_url_subs: tuple[str, ...], skip_seed_hosts: set[str]):
    seen_session: set[str] = set()

    # Tahap 1: Prioritas tertinggi dari triage thumbnail image_queue (queue.jsonl)
    for item in _load_queue(QUEUE_PATH, seen_hashes, skip_domains_all, skip_subs, skip_url_subs, skip_seed_hosts):
        if item.key_hash in seen_session:
            continue
        seen_session.add(item.key_hash)
        yield item.key_hash, item.target_url, "image_queue", item.sample_pages, item.meta

    def _emit_batch(urls: list[str], is_seed: bool = False) -> tuple[int, list[tuple[str, str]]]:
        raw_valid, emitted = 0, []
        for raw_u in urls:
            key, target_url, drop_rsn = _normalize_candidate(raw_u, skip_domains_all, skip_subs, skip_url_subs, skip_seed_hosts)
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

    # Tahap 2: Panen tautan dari toko benih
    seed_budget = min(RUN["seed_max_seconds"], max(15.0, (SOFT_DEADLINE - START_TS) * RUN["seed_budget_fraction"]))
    _, seed_emitted = _emit_batch(_collect_seed_candidates(min(SOFT_DEADLINE, time.time() + seed_budget), max(MAX_STORES * 3, 20)), is_seed=True)
    _log(f"[phase] seed yield={len(seed_emitted)}")
    for kh, target_url in seed_emitted:
        yield kh, target_url, "seed", None, None

    # Tahap 3: Text search hit-and-run + fallback ke engine sehat
    queries = DISC["queries"]
    tasks: deque[tuple[int, str, int]] = deque(
        (q_idx, q, page) for page in range(RUN["pages_per_query"]) for q_idx, q in enumerate(queries)
    )
    tried_by: dict[tuple[int, int], set[str]] = {}
    host_blk: Counter[str] = Counter()
    host_tripped: set[str] = set()
    allow_second_pass = bool(ENG_CFG.get("allow_second_pass", RUN.get("engine_allow_second_pass", True)))
    max_passes = max(1, int(ENG_CFG.get("max_passes", 4)))
    max_blk = int(RUN["engine_max_consecutive_blocks"])
    max_cap = int(RUN["engine_max_consecutive_captcha"])
    max_err = int(RUN["engine_max_consecutive_errors"])
    max_emp = int(RUN["engine_max_consecutive_empty"])
    max_fail = int(ENG_CFG.get("max_consecutive_failures", max(max_blk, max_err, max_emp)))
    max_host_blk = int(RUN.get("engine_host_max_consecutive_blocks", 4))

    _log(f"[phase] queries start ({len(queries)}q x {RUN['pages_per_query']}p, eng={len(engine_state)}, second_pass={int(allow_second_pass)})")
    for pass_num in range(1, max_passes + 1):
        if not tasks or time.time() >= SOFT_DEADLINE or (pass_num > 1 and not allow_second_pass):
            return
        alive = [e for e in engine_state if not e.tripped and e.host not in host_tripped]
        if not alive:
            _log("[phase] semua engine/host sudah trip circuit-breaker; akhiri fase query")
            return
        for e in alive:
            e.pass_used = 0
        if pass_num > 1:
            alive.sort(key=lambda e: (-(e.ok_new + e.ok_filtered), -e.ok_new))
        STATS["passes"] = pass_num
        pass_runs = rr_idx = 0
        _log(f"[phase] query pass {pass_num} (tasks={len(tasks)} alive={len(alive)})")

        while tasks and time.time() < SOFT_DEADLINE:
            eligible = [e for e in alive if not e.tripped and e.host not in host_tripped and e.pass_used < e.max_q]
            if not eligible:
                break
            eng = eligible[rr_idx % len(eligible)]
            rr_idx += 1

            picked = None
            for _ in range(len(tasks)):
                cand = tasks.popleft()
                tkey = (cand[0], cand[2])
                if eng.name not in tried_by.get(tkey, ()) and (cand[2] == 0 or eng.paginated):
                    picked = cand
                    break
                tasks.append(cand)
            if picked is None:
                eng.pass_used = eng.max_q
                continue

            q_idx, q, page = picked
            tkey = (q_idx, page)
            tried_by.setdefault(tkey, set()).add(eng.name)
            eng.pass_used += 1
            eng.total_used += 1
            pass_runs += 1

            url = eng.format_url(q, page)
            st, body, reason = fetch_ex(url, accept_types=("html", "xhtml", "xml", "rss"), check_robots=RESPECT_ENGINE_ROBOTS, is_engine=True)
            if reason == "deadline":
                return
            need_browser = reason in ("http_blocked", "challenge_202") or (
                st == 200 and (not body or _looks_like_captcha(body) or _looks_like_soft_block(body))
            )
            if need_browser and BROW_FOR_ENGINES and _BROWSER.enabled():
                bs, bbody, brsn = _BROWSER.fetch(url, SOFT_DEADLINE, block_images=True)
                if bs == 200 and bbody and not _looks_like_captcha(bbody):
                    st, body, reason = bs, bbody, brsn
                    eng.browser_ok += 1

            emitted: list[tuple[str, str]] = []
            if st == 200 and body and reason not in ("robots", "http_blocked", "challenge_202", "timeout", "error"):
                raw_valid, emitted = _emit_batch(_extract_serp_links(url, body))
                outcome = _classify_serp_200(body, raw_valid, len(emitted))
            elif reason in ("robots", "http_blocked", "challenge_202"):
                outcome = reason
            else:
                outcome = reason if reason != "ok" else f"http_{st}"

            match outcome:
                case "ok_new" | "ok_filtered":
                    if outcome == "ok_new":
                        eng.ok_new += 1
                        STATS["ok_new"] += 1
                    else:
                        eng.ok_filtered += 1
                        STATS["ok_filtered"] += 1
                    eng.c_blk = eng.c_cap = eng.c_err = eng.c_empty = eng.c_fail = 0
                    host_blk[eng.host] = 0
                    for kh, target_url in emitted:
                        yield kh, target_url, "query", None, None
                case _:
                    # Kembalikan task ke antrean agar bisa dioper ke engine sehat lain
                    if any(not e.tripped and e.host not in host_tripped and e.name not in tried_by[tkey] and (page == 0 or e.paginated) for e in engine_state):
                        tasks.appendleft(picked)
                    eng.c_fail += 1
                    match outcome:
                        case "robots":
                            eng.robots += 1; eng.c_blk += 1; host_blk[eng.host] += 1
                            if eng.c_blk >= max_blk or eng.c_fail >= max_fail:
                                _trip_engine(eng, "robots")
                        case "http_blocked" | "challenge_202":
                            eng.http_blk += 1; eng.c_blk += 1; host_blk[eng.host] += 1
                            if eng.c_blk >= max_blk or eng.c_fail >= max_fail:
                                _trip_engine(eng, outcome if outcome == "challenge_202" else f"http_{st}")
                        case "captcha_200":
                            STATS["captcha_blocked"] += 1; STATS["fetch_blocked"] += 1
                            eng.captcha_200 += 1; eng.c_cap += 1; host_blk[eng.host] += 1
                            if eng.c_cap >= max_cap or eng.c_fail >= max_fail:
                                _trip_engine(eng, "captcha_200")
                        case "soft_block_200":
                            STATS["soft_block_200"] += 1; STATS["fetch_blocked"] += 1
                            eng.soft_block_200 += 1; eng.c_blk += 1; host_blk[eng.host] += 1
                            if eng.c_blk >= max_blk or eng.c_fail >= max_fail:
                                _trip_engine(eng, "soft_block_200")
                        case "empty_200":
                            STATS["empty_200"] += 1; eng.empty_200 += 1; eng.c_empty += 1
                            if eng.c_empty >= max_emp or eng.c_fail >= max_fail:
                                _trip_engine(eng, "empty_200")
                        case _:
                            eng.err += 1; eng.c_err += 1
                            if eng.c_err >= max_err or eng.c_fail >= max_fail:
                                _trip_engine(eng, outcome)
                    if host_blk[eng.host] >= max_host_blk and eng.host not in host_tripped:
                        host_tripped.add(eng.host)
                        _log(f"[engine-host] {eng.host} TRIPPED ({host_blk[eng.host]} blokir beruntun)")
            _maybe_progress()

        if pass_runs == 0:
            break


def _normalize_number(raw: str, currency: str = "USD") -> float | None:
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


def _to_usd(amount: float | None, currency: str | None) -> float | None:
    rate = RATES.get((currency or "USD").upper().strip())
    return round(amount / rate, 2) if (amount is not None and rate and rate > 0) else None


def _clean_email(raw: str) -> str | None:
    e = re.sub(r"^(?:u003e|%20)+", "", raw.strip().lower().strip(".,;:()<>[]\"'"))
    local, sep, domain = e.partition("@")
    if not sep or not local or "." not in domain:
        return None
    tld = domain.rsplit(".", 1)[-1]
    return None if (not tld.isalpha() or len(tld) < 2 or any(sub in e for sub in IGNORE_EMAILS)) else e


def _is_candidate_image(im: dict) -> bool:
    src = (im.get("src") or "").strip()
    return src.startswith(("http://", "https://")) and not any(p in (src + " " + (im.get("alt") or "")).lower() for p in SKIP_IMG_PATS)


def analyze(start: str, snowball_out: list[str] | None = None, sample_pages: list[str] | None = None) -> dict[str, object] | None:
    global _detector_dead
    if not (sp := _safe_urlparse(start)):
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
    max_pages, max_queue = int(RUN["max_pages_per_store"]), int(RUN["max_queue_size"])

    # Prioritaskan halaman produk/sumber dari image_queue agar foto pemicu ikut diperiksa
    for sp_url in sample_pages or ():
        if (pp := _safe_urlparse(sp_url)) and pp.scheme in ("http", "https") and pp.netloc.lower().removeprefix("www.") == base_host:
            clean_sp = sp_url.split("#")[0]
            if clean_sp not in queued and not any(x in clean_sp.lower() for x in _ASSET_SKIP) and len(prod_queue) < max_queue:
                prod_queue.append(clean_sp)
                queued.add(clean_sp)
                if clean_sp not in product_urls and any(p in clean_sp.lower() for p in PRODUCT_PATS):
                    product_urls.append(clean_sp)

    def _next_url() -> str | None:
        if not pages and start not in visited:
            return start
        if contact_queue and not has_contact_page and len(pages) >= max_pages - 1:
            return contact_queue.pop(0)
        if prod_queue and not has_product_page:
            return prod_queue.pop(0)
        if cat_queue:
            return cat_queue.pop(0)
        if prod_queue:
            return prod_queue.pop(0)
        return contact_queue.pop(0) if contact_queue else None

    for _ in range(max_pages * 3 + 5):
        if len(pages) >= max_pages or time.time() >= store_deadline:
            break
        if not (url := _next_url()):
            break
        if url in visited:
            continue
        visited.add(url)
        st, body, reason = fetch_ex(url, accept_types=("html", "xhtml"), deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS)
        if reason != "robots" and not used_browser and BROW_FOR_STORES and _BROWSER.enabled():
            if reason in ("http_blocked", "challenge_202") or (st == 200 and (len(body) < MIN_HTML_BYTES or _looks_like_captcha(body))):
                bs, bbody, brsn = _BROWSER.fetch(url, store_deadline, block_images=False, min_bytes=min(400, MIN_HTML_BYTES))
                if bs == 200 and bbody:
                    st, body, reason, used_browser = bs, bbody, brsn, True
        if st != 200 or not body:
            continue
        pages.append(url)
        lu_cur = url.lower()
        has_product_page = has_product_page or any(p in lu_cur for p in PRODUCT_PATS)
        has_contact_page = has_contact_page or any(k in lu_cur for k in CONTACT_KWS)
        dom = parse(url, body)

        if not _detector_dead and not img_stopped:
            page_img = 0
            cands = list(dom.images)
            if og_img := (dom.meta.get("image") or dom.meta.get("image:secure_url") or "").strip():
                cands.insert(0, {"src": urljoin(url, og_img), "alt": "og:image"})
            for im in cands:
                if _detector_dead or img_stopped or time.time() >= store_deadline or img_checked >= RUN["max_images_per_store"] or page_img >= RUN["max_images_per_page"]:
                    break
                if not _is_candidate_image(im) or im["src"] in img_seen:
                    continue
                img_seen.add(im["src"])
                try:
                    if not (data := fetch_image(im["src"], deadline=store_deadline)):
                        continue
                    d = detect(data, min_dim=RUN["min_image_dim"])
                    img_checked += 1
                    page_img += 1
                    for k in ("face", "hand", "person", "skin_ratio"):
                        detected[k] = max(detected[k], d[k])
                    if d["mannequin_likely"]:
                        detected["mannequin_hits"] += 1
                    elif (
                        (d["face"] > 0.6 and d["hand"] > 0.5 and d["person"] > 0.6 and d["skin_ratio"] > 0.05)
                        or (d["hand"] >= 0.7 and d["skin_ratio"] >= 0.25)
                        or (d["face"] >= 0.65 and d["skin_ratio"] >= 0.08)
                    ):
                        detected["human_strong_hits"] += 1
                        if EARLY_STOP_HUMAN > 0 and detected["human_strong_hits"] >= EARLY_STOP_HUMAN:
                            img_stopped = True
                            STATS["early_stops"] += 1
                            break
                    elif d["face"] > 0.35 or d["hand"] > 0.45 or d["person"] > 0.4:
                        detected["human_soft_hits"] += 1
                except Exception as e:
                    if "detektor nonaktif" in str(e).lower():
                        _detector_dead = True
                        STATS["detector_dead"] = 1
                        _log("[detect] model ONNX nonaktif; hentikan pemindaian gambar di run ini")
                        break
                    STATS["img_err"] += 1

        alt = " ".join((i["alt"] or "").lower() for i in dom.images)
        human += sum(alt.count(k) for k in HUMAN_ALT_KWS)
        text = " ".join(dom.text)
        for p in products_from_jsonld(dom.jsonld):
            curr = (p.get("currency") or "USD").upper().strip()
            if (usd := _to_usd(_normalize_number(str(p["price"]), curr), curr) if p.get("price") is not None else None) is not None:
                prices_usd.append(usd)
                jsonld_currencies[curr] += 1
            if p.get("url") and p["url"] not in product_urls:
                product_urls.append(p["url"])
        for m in PRICE.finditer(text):
            curr = SYMBOL_TO_CURR.get(m.group(1).lower())
            if (usd := _to_usd(_normalize_number(m.group(2), curr), curr) if curr else None) is not None:
                prices_usd.append(usd)
                text_currencies[curr] += 1
        for raw_e in EMAIL.findall(text):
            if ce := _clean_email(raw_e):
                emails.add(ce)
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
                if ce := _clean_email(unquote(u[7:].split("?")[0])):
                    emails.add(ce)
                continue
            if not (lp := _safe_urlparse(u)) or lp.scheme not in ("http", "https"):
                continue
            if lp.netloc.lower().removeprefix("www.") != base_host:
                if RUN["enable_snowball"] and len(ext_candidates) < RUN["max_snowball_per_store"]:
                    if any(k in (item["text"] + " " + u).lower() for k in SEED_KWS):
                        ext_candidates.append(u)
                continue
            lu = u.lower()
            if any(x in lu for x in _ASSET_SKIP):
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

    if time.time() >= store_deadline and time.time() < SOFT_DEADLINE:
        STATS["store_timeouts"] += 1
    if not pages:
        return None
    store_currency = jsonld_currencies.most_common(1)[0][0] if jsonld_currencies else (
        text_currencies.most_common(1)[0][0] if text_currencies else "USD"
    )
    if time.time() < store_deadline:
        st, body, _ = fetch_ex(origin + "/products.json?limit=50", accept_types=("json",), deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS)
        if st == 200 and body:
            try:
                products = json.loads(body).get("products", [])
                shopify_json_ok = isinstance(products, list) and bool(products)
                for p in products:
                    h = (p.get("handle") or "").strip()
                    if h and f"{origin}/products/{h}" not in product_urls:
                        product_urls.append(f"{origin}/products/{h}")
                    for v in p.get("variants", []):
                        if v.get("price") is not None and (usd := _to_usd(_normalize_number(str(v["price"]), store_currency), store_currency)) is not None:
                            prices_usd.append(usd)
            except Exception:
                pass
    if time.time() < store_deadline:
        st, body, _ = fetch_ex(origin + "/sitemap.xml", accept_types=("xml", "rss", "text/plain"), deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS)
        if st == 200 and body:
            sub_sitemaps = []
            for u in sitemap_urls(body):
                if any(p in u.lower() for p in PRODUCT_PATS) and u not in product_urls:
                    product_urls.append(u)
                elif "sitemap_product" in u.lower() and u.lower().endswith(".xml"):
                    sub_sitemaps.append(u)
            if time.time() < store_deadline and RUN["follow_product_sitemap"] and sub_sitemaps and not any(
                any(p in x.lower() for p in PRODUCT_PATS) for x in product_urls
            ):
                s2, s2_body, _ = fetch_ex(sub_sitemaps[0], accept_types=("xml", "rss", "text/plain"), deadline=store_deadline, check_robots=RESPECT_STORE_ROBOTS)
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
    has_store_signal = bool(shopify_json_ok or product_urls or jsonld_currencies)
    if not has_store_signal:
        score -= 3
    if img_checked == 0:
        score = min(score, 2 if has_store_signal else 1)
    if detected["human_strong_hits"] > 0:
        score -= 6
    elif detected["human_soft_hits"] > 0 and detected["mannequin_hits"] < detected["human_soft_hits"]:
        score -= 4 if detected["mannequin_hits"] == 0 else 2
    if snowball_out is not None and RUN["enable_snowball"] and score >= FILT["snowball_min_score"]:
        snowball_out.extend(ext_candidates)

    return {
        "store": sp.netloc, "start_url": start, "pages": pages,
        "catalog_urls": catalog_urls[:8], "product_urls": product_urls[:12],
        "price_count": len(prices), "price_min": prices[0] if prices else None, "price_max": prices[-1] if prices else None,
        "pct_above_150": round(len(above) / len(prices), 2) if prices else 0,
        "band_200_700_count": len(band), "currency_hint": store_currency,
        "has_store_signal": has_store_signal, "has_contact_page": has_contact_page, "shopify_json_ok": shopify_json_ok,
        "emails": sorted(emails)[:5], "instagram": sorted(igs)[:5],
        "mannequin_signals": mannequin, "human_signals": human,
        "detected": detected, "images_checked": img_checked, "score": score, "ts": int(time.time()),
    }


def main() -> None:
    n = 0
    seen_hashes = _load_seen(SEEN_PATH)
    snowball_queue: deque[tuple[str, str]] = deque()
    snowball_seen: set[str] = set()
    engine_state = _load_engines()
    eng_hosts = {e.host.removeprefix("www.") for e in engine_state if e.host != "unknown"}
    skip_domains_all = list({d.lower() for d in DISC["skip_domains"]} | eng_hosts)
    skip_subs = [s.lower() for s in DISC["skip_host_substrings"]]
    skip_url_subs = tuple(s.lower() for s in DISC.get("skip_url_substrings", []))
    skip_seed_hosts = _seed_hosts() if DISC["skip_seed_stores"] else set()
    out_f = OUT_PATH.open("a", encoding="utf-8")

    def _enqueue_snowball(raw_urls: list[str]) -> None:
        for raw_u in raw_urls:
            if len(snowball_queue) >= RUN["max_snowball_queue"]:
                return
            key, target_url, _ = _normalize_candidate(raw_u, skip_domains_all, skip_subs, skip_url_subs, skip_seed_hosts)
            if not key or not target_url:
                continue
            if (kh := _hash_key(key)) in seen_hashes or kh in snowball_seen:
                continue
            snowball_seen.add(kh)
            snowball_queue.append((kh, target_url))
            STATS["snowball_queued"] += 1

    def _process_store(key_hash: str, start: str, src: str, sample_pages=None, queue_meta=None) -> None:
        nonlocal n
        t0, sb_found = time.time(), []
        STATS["tried"] += 1
        try:
            row = analyze(start, snowball_out=sb_found, sample_pages=sample_pages)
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
        row["source"] = src
        if queue_meta is not None:
            row["queue_meta"] = queue_meta
        out_f.write(json.dumps(row, ensure_ascii=False) + "\n")
        out_f.flush()
        seen_hashes[key_hash] = None
        n += 1
        STATS["analyzed"] = n
        if src == "snowball":
            STATS["snowball_analyzed"] += 1
        elif src == "image_queue":
            STATS["queue_analyzed"] += 1
        if sb_found:
            _enqueue_snowball(sb_found)
        d = row["detected"]
        _log(
            f"[store] #{n} src={src} score={row['score']} sig={int(row['has_store_signal'])} "
            f"prices={row['price_count']} imgs={row['images_checked']} man={d['mannequin_hits']} "
            f"h_st={d['human_strong_hits']} h_sf={d['human_soft_hits']} "
            f"contact={int(bool(row['emails'] or row['instagram']))} dt={int(time.time() - t0)}s"
        )
        _maybe_progress()

    _log(
        f"[start] max_stores={MAX_STORES} min={round(RUN_SECONDS / 60, 1)} eng={len(engine_state)} "
        f"queue={QUEUE_PATH if USE_QUEUE else 'off'} seen={len(seen_hashes)} salt={'on' if DEDUP_SALT else 'off'} "
        f"rob_e={int(RESPECT_ENGINE_ROBOTS)} rob_s={int(RESPECT_STORE_ROBOTS)} store_cap={STORE_MAX_SECONDS}s"
    )
    try:
        for kh, start, src, sample_pages, qmeta in discover(
            seen_hashes, engine_state, skip_domains_all, skip_subs, skip_url_subs, skip_seed_hosts
        ):
            if n >= MAX_STORES or time.time() >= SOFT_DEADLINE:
                break
            _process_store(kh, start, src, sample_pages=sample_pages, queue_meta=qmeta)
            if snowball_queue and n < MAX_STORES and time.time() < SOFT_DEADLINE:
                sb_kh, sb_url = snowball_queue.popleft()
                if sb_kh not in seen_hashes:
                    _process_store(sb_kh, sb_url, "snowball")
        while snowball_queue and n < MAX_STORES and time.time() < SOFT_DEADLINE:
            sb_kh, sb_url = snowball_queue.popleft()
            if sb_kh not in seen_hashes:
                _process_store(sb_kh, sb_url, "snowball")
    finally:
        _BROWSER.close()
        try:
            _save_seen(SEEN_PATH, seen_hashes, RUN["max_seen_entries"])
        except Exception as e:
            _log(f"[error] gagal menyimpan state deduplikasi: {type(e).__name__}")
        STATS["analyzed"] = n
        STATS["engines"] = [e.to_dict() for e in engine_state if e.total_used > 0 or e.tripped]
        _maybe_progress(force=True)
        _log(json.dumps({"stats": STATS}))
        out_f.write(json.dumps({"summary": True, "stores": n, "stats": STATS, "ts": int(time.time())}) + "\n")
        out_f.close()


if __name__ == "__main__":
    main()
    
