#!/usr/bin/env python3
"""
Makes downloaded gazettes searchable by adding an invisible OCR text layer.

Only pages that need it are processed:
  * pages with no text at all (scanned images), and
  * pages whose text cannot be searched: Hindi set in old non-Unicode fonts (HP, UP, Bihar),
    or an earlier OCR layer in the wrong script (Assam's Assamese read as Malayalam).

The page images are never re-encoded. Each processed page gets one extra layer of invisible text,
so a file grows by only a few KB per page. Files already processed are marked and skipped.

Used by the Gazette Downloader app after each state's download. It also works on its own:
    python gazette_ocr.py --state hp "~/Gazette Downloads/Himachal Pradesh"
    python gazette_ocr.py --lang hin+eng some_file.pdf

Needs: pypdfium2, pikepdf, and the Tesseract program (bundled with the app; on your own machine,
install it from your package manager). Language models download on first use into
~/.gazette_downloader/tessdata.
"""
from __future__ import annotations

import argparse
import csv
import datetime as dt
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import urllib.request
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Optional, Tuple

import pikepdf
import pypdfium2 as pdfium

CACHE = Path.home() / ".gazette_downloader"
TESSDATA = Path(os.environ.get("GAZETTE_TESSDATA", CACHE / "tessdata"))
# "fast" models: about five times quicker than tessdata_best, and close to it on printed English.
MODEL_URL = "https://github.com/tesseract-ocr/tessdata_fast/raw/main/{lang}.traineddata"
FONT_URL = "https://github.com/tesseract-ocr/tessdata/raw/main/pdf.ttf"  # Tesseract's invisible font
MARK = "/GazetteDownloaderOCR"   # written to the PDF's info dictionary once processed
DPI = 300
MAX_SIDE_PX = 5000                # cap for very large pages, keeps memory and time in check
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)
# pdfium (the PDF renderer) is not thread-safe: every call into it goes through this lock. Only the
# Tesseract runs, which are separate programs and take most of the time, happen in parallel.
PDFIUM = threading.RLock()

# Tesseract languages per state: the state's own language first, then English.
STATE_LANGS: Dict[str, str] = {
    "andaman": "eng+hin", "andhrapradesh": "tel+eng", "arunachal": "eng", "assam": "asm+eng",
    "bihar": "hin+eng", "chandigarh": "eng+hin", "chhattisgarh": "hin+eng", "delhi": "hin+eng",
    "dnhdd": "eng+guj", "goa": "eng+mar", "gujarat": "guj+eng", "haryana": "hin+eng", "hp": "hin+eng",
    "jharkhand": "hin+eng", "jk": "eng+urd", "karnataka": "kan+eng", "kerala": "mal+eng",
    "ladakh": "eng+hin", "lakshadweep": "eng+mal", "madhyapradesh": "hin+eng", "maharashtra": "mar+eng",
    "manipur": "eng+ben", "meghalaya": "eng", "mizoram": "eng", "nagaland": "eng", "odisha": "ori+eng",
    "puducherry": "eng+tam", "punjab": "pan+eng", "rajasthan": "hin+eng", "sikkim": "eng+nep",
    "tamilnadu": "tam+eng", "telangana": "tel+eng", "tripura": "eng+ben", "up": "hin+eng",
    "uttarakhand": "hin+eng",
}
# Unicode block of each Tesseract language's script, used to judge whether existing text is usable.
SCRIPT_OF = {"hin": (0x900, 0x97F), "mar": (0x900, 0x97F), "nep": (0x900, 0x97F), "asm": (0x980, 0x9FF),
             "ben": (0x980, 0x9FF), "pan": (0xA00, 0xA7F), "guj": (0xA80, 0xAFF), "ori": (0xB00, 0xB7F),
             "tam": (0xB80, 0xBFF), "tel": (0xC00, 0xC7F), "kan": (0xC80, 0xCFF), "mal": (0xD00, 0xD7F),
             "urd": (0x600, 0x6FF)}
INDIC = (0x900, 0xD7F)
COMMON_EN = set("the of and to in by for is be as on with under shall this that or any from notification "
                "government section act rules order hereby state date no published department".split())

Log = Callable[[str], None]


# ---------------------------------------------------------------------------
# Tesseract and its language models
# ---------------------------------------------------------------------------
def _bundle_dir() -> Path:
    return Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))


def find_tesseract(log: Log = print) -> Optional[str]:
    """The app ships Tesseract as a zip; unpack it once into the user's cache folder."""
    env = os.environ.get("GAZETTE_TESSERACT")
    if env and Path(env).exists():
        return env
    exe = "tesseract.exe" if os.name == "nt" else "tesseract"
    bundle = _bundle_dir() / "tesseract_bundle.zip"
    if bundle.exists():
        stamp = str(int(bundle.stat().st_size))
        target = CACHE / f"tesseract-{stamp}"
        found = _programs(target, exe)
        if not found:
            log("[OCR] Setting up the text-recognition program (one time only) ...")
            tmp = CACHE / f"tesseract-unpack-{os.getpid()}"
            shutil.rmtree(tmp, ignore_errors=True)
            tmp.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(bundle) as z:
                z.extractall(tmp)
            for f in tmp.rglob("*"):
                if f.is_file() and (f.name == exe or f.suffix in (".dylib", "") and os.name != "nt"):
                    f.chmod(0o755)
            shutil.rmtree(target, ignore_errors=True)
            tmp.rename(target)
            found = _programs(target, exe)
        if found:
            return str(found[0])
    return shutil.which("tesseract")


def _ensure_font(tess: Optional[str], log: Log) -> bool:
    """Tesseract's PDF output needs pdf.ttf beside the language models: copy it from the bundle or fetch it."""
    dest = TESSDATA / "pdf.ttf"
    if dest.exists() and dest.stat().st_size > 100:
        return True
    roots = [Path(tess).resolve().parent.parent] if tess else []
    roots += [Path("/usr/share/tesseract-ocr"), Path("/usr/local/share"), Path("/opt/homebrew/share")]
    for root in roots:
        try:
            for cand in root.rglob("pdf.ttf"):
                shutil.copyfile(cand, dest)
                return True
        except OSError:
            continue
    try:
        req = urllib.request.Request(FONT_URL, headers={"User-Agent": "GazetteDownloader"})
        with _urlopen(req) as r:
            dest.write_bytes(r.read())
        return True
    except Exception as e:
        log(f"[OCR] Could not get Tesseract's PDF font: {e}")
        return False


def _programs(root: Path, exe: str) -> List[Path]:
    if not root.exists():
        return []
    return sorted((p for p in root.rglob(exe) if p.is_file()), key=lambda p: len(p.parts))


def ensure_langs(langs: str, log: Log = print, tess: Optional[str] = None) -> bool:
    TESSDATA.mkdir(parents=True, exist_ok=True)
    ok = _ensure_font(tess, log)
    for lang in langs.split("+"):
        dest = TESSDATA / f"{lang}.traineddata"
        if dest.exists() and dest.stat().st_size > 100_000:
            continue
        bundled = _bundle_dir() / f"{lang}.traineddata"  # the app ships the English model
        if bundled.exists():
            shutil.copyfile(bundled, dest)
            continue
        log(f"[OCR] Downloading the {lang} language model (one time only) ...")
        try:
            tmp = dest.with_suffix(".part")
            req = urllib.request.Request(MODEL_URL.format(lang=lang), headers={"User-Agent": "GazetteDownloader"})
            with _urlopen(req) as r, open(tmp, "wb") as f:
                shutil.copyfileobj(r, f)
            tmp.replace(dest)
        except Exception as e:
            log(f"[OCR] Could not download the {lang} model: {e}")
            ok = False
    return ok


def _urlopen(req: urllib.request.Request):
    try:  # use the operating system's certificates where available (same as the scraper)
        import ssl
        import truststore  # type: ignore[import-not-found]
        return urllib.request.urlopen(req, timeout=120, context=truststore.SSLContext(ssl.PROTOCOL_TLS_CLIENT))
    except ImportError:
        return urllib.request.urlopen(req, timeout=120)


# ---------------------------------------------------------------------------
# Which pages need OCR
# ---------------------------------------------------------------------------
SCAN_COVER = 0.4       # an image covering this share of the page ...
SCAN_MAX_CHARS = 1000  # ... with less typed text than this is treated as a scan (typed pages hold several thousand)


def page_problem(text: str, langs: str, scanned_only: bool = False, image_cover: float = 0.0) -> str:
    """'' if the page's existing text is usable, otherwise a short reason."""
    chars = len(re.sub(r"\s", "", text))
    if chars < 25:
        return "no text"
    if image_cover >= SCAN_COVER and chars < SCAN_MAX_CHARS:
        return "scan with a typed header"   # e.g. a typed masthead above a scanned notification
    if scanned_only:
        return ""
    main = langs.split("+")[0]
    toks = re.findall(r"[A-Za-z]{2,}", text)
    en_ratio = sum(t.lower() in COMMON_EN for t in toks) / max(len(toks), 1)
    lo, hi = SCRIPT_OF.get(main, (0, -1))
    own = sum(1 for ch in text if lo <= ord(ch) <= hi)
    indic = sum(1 for ch in text if INDIC[0] <= ord(ch) <= INDIC[1])
    if main != "eng" and indic - own > 50 and indic - own > own:
        return "wrong script"       # e.g. Assamese recognised as Malayalam by an earlier OCR
    if main != "eng" and len(toks) > 40 and en_ratio < 0.06 and own < 20:
        return "unreadable font"    # e.g. Hindi in Kruti Dev: 'fgekpy izns'k' for हिमाचल प्रदेश
    return ""


def pages_needing_ocr(path: Path, langs: str, scanned_only: bool = False) -> Tuple[List[Tuple[int, str]], int]:
    with PDFIUM:
        return _pages_needing_ocr(path, langs, scanned_only)


def _pages_needing_ocr(path: Path, langs: str, scanned_only: bool = False) -> Tuple[List[Tuple[int, str]], int]:
    pdf = pdfium.PdfDocument(str(path))
    try:
        out = []
        for i in range(len(pdf)):
            page = pdf[i]
            tp = page.get_textpage()
            reason = page_problem(tp.get_text_range(), langs, scanned_only, _image_cover(page))
            tp.close()
            page.close()
            if reason:
                out.append((i, reason))
        return out, len(pdf)
    finally:
        pdf.close()


def _image_cover(page: "pdfium.PdfPage") -> float:
    """Share of the page covered by its largest image (scanned pages are one big image)."""
    try:
        w, h = page.get_size()
        area = max(w * h, 1.0)
        best = 0.0
        for obj in page.get_objects(filter=[pdfium.raw.FPDF_PAGEOBJ_IMAGE], max_depth=3):
            box = obj.get_bounds() if hasattr(obj, "get_bounds") else obj.get_pos()
            left, bottom, right, top = box[:4]
            cover = max(0.0, min(right, w) - max(left, 0.0)) * max(0.0, min(top, h) - max(bottom, 0.0)) / area
            best = max(best, cover)
        return best
    except Exception:
        return 0.0


def already_done(path: Path) -> bool:
    try:
        with pikepdf.open(path) as pdf:
            return MARK in pdf.docinfo
    except Exception:
        return False


# ---------------------------------------------------------------------------
# OCR one page into a text-only PDF page
# ---------------------------------------------------------------------------
def _render_pgm(path: Path, index: int, out: Path) -> None:
    with PDFIUM:
        _render_pgm_locked(path, index, out)


def _render_pgm_locked(path: Path, index: int, out: Path) -> None:
    pdf = pdfium.PdfDocument(str(path))
    try:
        page = pdf[index]
        w, h = page.get_size()
        scale = min(DPI / 72, MAX_SIDE_PX / max(w, h, 1))
        bmp = page.render(scale=scale, grayscale=True)
        width, height, stride = bmp.width, bmp.height, bmp.stride
        buf = bytes(bmp.buffer)
        with open(out, "wb") as f:  # plain greyscale image Tesseract reads directly
            f.write(f"P5\n{width} {height}\n255\n".encode())
            for y in range(height):
                f.write(buf[y * stride: y * stride + width])
        page.close()
    finally:
        pdf.close()


def looks_english(text: str) -> bool:
    """True if OCR output reads as English. A Hindi or Odia page read with the English model comes out as
    letter salad ('Wietenit A Wenltste DAH'), which has almost none of the common English words."""
    toks = [t.lower() for t in re.findall(r"[A-Za-z]{2,}", text)]
    hits = sum(t in COMMON_EN for t in toks)
    return hits >= 3 and hits / max(len(toks), 1) >= 0.04


def _ocr_page(tess: str, path: Path, index: int, langs: str, work: Path) -> Optional[Path]:
    img = work / f"p{index}.pgm"
    base = work / f"p{index}"
    _render_pgm(path, index, img)
    env = dict(os.environ, TESSDATA_PREFIX=str(TESSDATA), OMP_THREAD_LIMIT="1")
    r = subprocess.run([tess, str(img), str(base), "-l", langs, "--dpi", str(DPI), "-c", "tessedit_create_pdf=1",
                        "-c", "tessedit_create_txt=1", "-c", "textonly_pdf=1"],
                       capture_output=True, env=env, creationflags=NO_WINDOW, timeout=900)
    img.unlink(missing_ok=True)
    pdf = base.with_suffix(".pdf")
    if r.returncode != 0 or not pdf.exists():
        raise RuntimeError((r.stderr or b"").decode("utf-8", "replace").strip()[-300:] or "tesseract failed")
    return pdf


# ---------------------------------------------------------------------------
# One file
# ---------------------------------------------------------------------------
def ocr_file(path: Path, langs: str, tess: str, workers: int, log: Log = print,
             english_only: bool = False) -> Dict[str, object]:
    result: Dict[str, object] = {"file": str(path), "pages": 0, "ocr_pages": 0, "reason": "", "before": path.stat().st_size,
                                 "after": path.stat().st_size, "status": "skipped"}
    if already_done(path):
        result["status"] = "already done"
        return result
    try:
        todo, n = pages_needing_ocr(path, langs, scanned_only=english_only)
    except Exception as e:
        result["status"] = f"unreadable PDF: {type(e).__name__}"
        return result
    result["pages"] = n
    if not todo:
        result["status"] = "has text"
        return result
    reasons = sorted({r for _, r in todo})
    result["reason"] = ", ".join(reasons)
    log(f"[OCR] {path.name}: {len(todo)} of {n} page(s) ({result['reason']})")
    with tempfile.TemporaryDirectory(prefix="gzocr") as td:
        work = Path(td)
        with ThreadPoolExecutor(max(1, workers)) as ex:
            futs = {i: ex.submit(_ocr_page, tess, path, i, langs, work) for i, _ in todo}
            layers = {}
            for i, f in futs.items():
                try:
                    layers[i] = f.result()
                except Exception as e:
                    log(f"[OCR] {path.name} page {i + 1}: {e}")
        failed_pages = len(todo) - len(layers)
        if english_only:  # keep only pages that came out as English; other scripts read as letter salad
            for i in list(layers):
                txt = layers[i].with_suffix(".txt")
                if not looks_english(txt.read_text(encoding="utf-8", errors="replace") if txt.exists() else ""):
                    del layers[i]
            result["skipped"] = len(todo) - failed_pages - len(layers)
        if not layers:
            result["status"] = "not english" if english_only and failed_pages < len(todo) else "failed"
            return result
        tmp_out = path.with_name(path.name + ".ocr-tmp")
        with pikepdf.open(path) as pdf:
            font_cache: Dict[str, pikepdf.Object] = {}
            for i, layer_path in sorted(layers.items()):
                with pikepdf.open(layer_path) as layer:
                    src = layer.pages[0]
                    pdf.pages[i].add_overlay(src)
                _share_fonts(pdf, pdf.pages[i], font_cache)
            pdf.docinfo[MARK] = f"{dt.date.today().isoformat()} {langs} pages:{','.join(str(i + 1) for i in sorted(layers))}"
            pdf.save(tmp_out, compress_streams=True, object_stream_mode=pikepdf.ObjectStreamMode.generate)
        os.replace(tmp_out, path)
    result.update(ocr_pages=len(layers), after=path.stat().st_size, status="done")
    return result


def _share_fonts(pdf: pikepdf.Pdf, page: pikepdf.Page, cache: Dict[str, pikepdf.Object]) -> None:
    """Every OCR layer brings its own copy of Tesseract's tiny invisible font; keep just one per file."""
    try:
        for xname, xobj in page.Resources.get("/XObject", {}).items():
            fonts = xobj.get("/Resources", {}).get("/Font", {})
            for fname, font in list(fonts.items()):
                base = str(font.get("/BaseFont", ""))
                if base.endswith("GlyphLessFont"):
                    if base in cache:
                        fonts[fname] = cache[base]
                    else:
                        cache[base] = font
    except Exception:
        pass


# ---------------------------------------------------------------------------
# Many files (what the app calls)
# ---------------------------------------------------------------------------
def ocr_files(files: Iterable[Path], langs: str, log: Log = print, index_csv: Optional[Path] = None,
              stop: Optional[threading.Event] = None, progress: Optional[Callable[[int, int, int], None]] = None,
              english_only: bool = False) -> Dict[str, int]:
    files = [Path(f) for f in files]
    totals = {"files": len(files), "ocr_files": 0, "ocr_pages": 0, "failed": 0, "not_english": 0}
    if not files:
        return totals
    tess = find_tesseract(log)
    if not tess:
        log("[OCR] The text-recognition program (Tesseract) was not found, so scanned files were left as they are.")
        totals["failed"] = len(files)
        return totals
    if not ensure_langs(langs, log, tess):
        totals["failed"] = len(files)
        return totals
    workers = max(1, (os.cpu_count() or 2) - 1)
    for k, f in enumerate(files, 1):
        if stop is not None and stop.is_set():
            break
        try:
            r = ocr_file(f, langs, tess, workers, log, english_only=english_only)
        except Exception as e:
            r = {"file": str(f), "status": f"failed: {e}", "pages": 0, "ocr_pages": 0, "reason": "", "before": 0, "after": 0}
        if r["status"] == "done":
            totals["ocr_files"] += 1
            totals["ocr_pages"] += int(r["ocr_pages"])
            grow = (int(r["after"]) - int(r["before"])) / 1024
            log(f"[OCR OK] {f.name}: {r['ocr_pages']} page(s) made searchable (+{grow:.0f} KB)")
        elif r["status"] == "not english":
            totals["not_english"] += 1
            log(f"[OCR SKIP] {f.name}: scanned pages are not in English, left as they are")
        elif str(r["status"]).startswith(("failed", "unreadable")):
            totals["failed"] += 1
            log(f"[OCR FAIL] {f.name}: {r['status']}")
        if index_csv is not None and r["status"] == "done":
            _append_index(index_csv, r, langs)
        if progress:
            progress(k, len(files), totals["ocr_files"])
    return totals


def _append_index(index_csv: Path, r: Dict[str, object], langs: str) -> None:
    new = not index_csv.exists()
    with open(index_csv, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new:
            w.writerow(["date", "file", "pages", "pages_ocr", "why", "languages", "bytes_before", "bytes_after"])
        w.writerow([dt.date.today().isoformat(), r["file"], r["pages"], r["ocr_pages"], r["reason"], langs, r["before"], r["after"]])


def main() -> None:
    ap = argparse.ArgumentParser(description="Add a searchable text layer to gazette PDFs that lack one.")
    ap.add_argument("paths", nargs="+", help="PDF files or folders")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--state", choices=sorted(STATE_LANGS), help="state key; picks the languages")
    g.add_argument("--lang", help="Tesseract languages, e.g. hin+eng")
    a = ap.parse_args()
    files: List[Path] = []
    for p in a.paths:
        p = Path(p).expanduser()
        files += sorted(p.rglob("*.pdf")) if p.is_dir() else [p]
    langs = a.lang or STATE_LANGS[a.state]
    t = ocr_files(files, langs, index_csv=None)
    print(t)


if __name__ == "__main__":
    main()
