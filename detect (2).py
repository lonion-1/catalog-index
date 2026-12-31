"""Detektor manusia OSS Apache-2.0: tinylens face/hand/person ONNX int8.
Plus tie-breaker ringan: rasio warna kulit di bbox face/hand, flag manekin."""
import hashlib, io, os, sys, time, urllib.request

SESS = None
SESS_ERROR = None
LABELS = ["face", "hand", "person"]
MODEL_URL = "https://huggingface.co/tinylens/face-hand-person-detector-small/resolve/main/onnx/model_quantized.onnx"

def _sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest().lower()

def _download_model(url, path, timeout=60, retries=3, expected_sha256=""):
    # Unduh ke file sementara dengan batas wall-clock, retry, & cek integritas atomik
    tmp_path = f"{path}.tmp"
    last_err = None
    total_retries = max(1, retries)
    for attempt in range(total_retries):
        try:
            print(f"[detect] mengunduh model ONNX (percobaan {attempt + 1}/{total_retries})...", file=sys.stderr, flush=True)
            dl_deadline = time.monotonic() + timeout
            req = urllib.request.Request(url, headers={"User-Agent": "CatalogIndex/1.0"})
            with urllib.request.urlopen(req, timeout=timeout) as resp, open(tmp_path, "wb") as f:
                while True:
                    if time.monotonic() > dl_deadline:
                        raise TimeoutError(f"Unduhan model melebihi batas {timeout}s")
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    f.write(chunk)
            size_bytes = os.path.getsize(tmp_path)
            if size_bytes == 0:
                raise RuntimeError("File model hasil unduhan kosong (0 byte)")
            if expected_sha256:
                actual = _sha256_file(tmp_path)
                if actual != expected_sha256:
                    raise RuntimeError(f"Checksum SHA-256 model tidak cocok: {actual}")
            os.replace(tmp_path, path)
            print(f"[detect] model ONNX siap ({size_bytes / 1_048_576:.2f} MB)", file=sys.stderr, flush=True)
            return
        except Exception as e:
            last_err = e
            print(f"[detect] gagal percobaan {attempt + 1}: {type(e).__name__}: {e}", file=sys.stderr, flush=True)
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
            if attempt + 1 < total_retries:
                time.sleep(2 ** attempt)
    raise RuntimeError(f"Gagal mengunduh model ONNX setelah {total_retries} percobaan: {last_err}")

def _sess():
    # Kalau model gagal dimuat sekali, jangan unduh ulang untuk tiap gambar
    global SESS_ERROR
    if SESS_ERROR is not None:
        raise RuntimeError(SESS_ERROR)
    try:
        return _load_sess()
    except Exception as e:
        SESS_ERROR = f"detektor nonaktif: {type(e).__name__}: {e}"
        print(f"[detect] {SESS_ERROR}", file=sys.stderr, flush=True)
        raise

def _load_sess():
    global SESS
    if SESS is None:
        import onnxruntime as ort
        path = os.environ.get("DETECTOR_MODEL", "model_quantized.onnx")
        expected_sha = os.environ.get("DETECTOR_SHA256", "").strip().lower()
        need_download = (not os.path.exists(path)) or (os.path.getsize(path) == 0)
        if not need_download and expected_sha:
            if _sha256_file(path) != expected_sha:
                os.remove(path)
                need_download = True
        if need_download:
            timeout = int(os.environ.get("DETECTOR_TIMEOUT") or "60")
            retries = int(os.environ.get("DETECTOR_RETRIES") or "3")
            _download_model(MODEL_URL, path, timeout=timeout, retries=retries, expected_sha256=expected_sha)
        SESS = ort.InferenceSession(path, providers=["CPUExecutionProvider"])
    return SESS

def _skin_ratio(img, box):
    """Rasio piksel mirip kulit (YCbCr) di bbox cx,cy,w,h relatif."""
    import numpy as np
    W, H = img.size
    cx, cy, w, h = box
    x0, x1 = max(0, int((cx - w / 2) * W)), min(W, int((cx + w / 2) * W))
    y0, y1 = max(0, int((cy - h / 2) * H)), min(H, int((cy + h / 2) * H))
    if x1 - x0 < 4 or y1 - y0 < 4:
        return 0.0
    crop = np.asarray(img.crop((x0, y0, x1, y1)).convert("YCbCr"), np.float32)
    y, cb, cr = crop[..., 0], crop[..., 1], crop[..., 2]
    skin = (y > 80) & (cb > 77) & (cb < 127) & (cr > 133) & (cr < 173)
    return round(float(skin.mean()), 3)

def detect(data, min_dim=32):
    """data: bytes gambar. Keluar skor maks per label + skin ratio + flag manekin."""
    import numpy as np
    from PIL import Image
    Image.MAX_IMAGE_PIXELS = 25_000_000
    img = Image.open(io.BytesIO(data)).convert("RGB")
    if img.size[0] < min_dim or img.size[1] < min_dim:
        return {"face": 0.0, "hand": 0.0, "person": 0.0, "skin_ratio": 0.0, "mannequin_likely": False}
    x = (np.asarray(img.resize((640, 640), Image.BILINEAR), np.float32) / 255).transpose(2, 0, 1)[None]
    scores, boxes = _sess().run(None, {"pixel_values": x})
    out = {LABELS[c]: round(float(scores[0, :, c].max()), 3) for c in range(3)}
    skin = 0.0
    for c in (0, 1):  # face, hand
        q = int(scores[0, :, c].argmax())
        if scores[0, q, c] > 0.3:
            skin = max(skin, _skin_ratio(img, boxes[0, q]))
    out["skin_ratio"] = skin
    out["mannequin_likely"] = bool(out["person"] > 0.8 and out["face"] < 0.2 and out["hand"] < 0.2)
    return out
