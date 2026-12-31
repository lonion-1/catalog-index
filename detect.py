"""Detektor manusia OSS Apache-2.0: tinylens face/hand/person ONNX int8."""
import io, os, urllib.request

SESS = None
LABELS = ["face", "hand", "person"]
MODEL_URL = "https://huggingface.co/tinylens/face-hand-person-detector-small/resolve/main/onnx/model_quantized.onnx"

def _sess():
    global SESS
    if SESS is None:
        import onnxruntime as ort
        path = os.environ.get("DETECTOR_MODEL", "model_quantized.onnx")
        if not os.path.exists(path):
            urllib.request.urlretrieve(MODEL_URL, path)
        SESS = ort.InferenceSession(path, providers=["CPUExecutionProvider"])
    return SESS

def detect(data, threshold=0.4):
    """data: bytes gambar. Keluar dict label->skor maks."""
    import numpy as np
    from PIL import Image
    img = Image.open(io.BytesIO(data)).convert("RGB")
    x = (np.asarray(img.resize((640, 640), Image.BILINEAR), np.float32) / 255).transpose(2, 0, 1)[None]
    scores, _ = _sess().run(None, {"pixel_values": x})
    return {LABELS[c]: round(float(scores[0, :, c].max()), 3) for c in range(3)}
