# PyInstaller recipe for the Gazette Downloader app. Run from the repository root:
#   pyinstaller build_cfg/gazette.spec
import sys
from PyInstaller.utils.hooks import collect_all, collect_submodules

ROOT = SPECPATH.rsplit("build_cfg", 1)[0] if "build_cfg" in SPECPATH else SPECPATH
datas, binaries, hidden = [], [], []
for pkg in ("selenium", "pdfminer", "truststore", "certifi", "pypdfium2", "pypdfium2_raw", "pikepdf"):
    d, b, h = collect_all(pkg)
    datas += d; binaries += b; hidden += h
hidden += collect_submodules("bs4") + collect_submodules("lxml") + [
    "requests", "urllib3", "charset_normalizer", "idna", "lxml.etree", "lxml.html", "html.parser",
    "csv", "hashlib", "argparse", "dataclasses", "concurrent.futures", "runpy",
]
# The scraper is shipped as a file and run by the app, so its own imports are listed above.
datas += [(ROOT + "/indian_state_gazette_platform.py", ".")]
# Tesseract for scanned gazettes: zipped by the build workflow, unpacked by the app on first use.
import os as _os
if _os.path.exists(ROOT + "/build_cfg/tesseract_bundle.zip"):
    datas += [(ROOT + "/build_cfg/tesseract_bundle.zip", ".")]
if _os.path.exists(ROOT + "/build_cfg/eng.traineddata"):
    datas += [(ROOT + "/build_cfg/eng.traineddata", ".")]

a = Analysis([ROOT + "/gazette_app.py"], datas=datas, binaries=binaries, hiddenimports=hidden,
             excludes=["tkinter", "matplotlib", "numpy", "pkg_resources", "setuptools"], noarchive=False)
pyz = PYZ(a.pure)
icon = ROOT + "/build_cfg/icon.ico" if sys.platform == "win32" else ROOT + "/build_cfg/icon.icns"

if sys.platform == "darwin":
    exe = EXE(pyz, a.scripts, [], exclude_binaries=True, name="Gazette Downloader", console=False, icon=icon)
    coll = COLLECT(exe, a.binaries, a.datas, name="Gazette Downloader")
    app = BUNDLE(coll, name="Gazette Downloader.app", icon=icon, bundle_identifier="in.nalsar.assl.gazettedownloader",
                 info_plist={"LSUIElement": True, "CFBundleShortVersionString": "1.0", "NSHighResolutionCapable": True})
else:
    exe = EXE(pyz, a.scripts, a.binaries, a.datas, [], name="Gazette Downloader", console=False,
              icon=icon if sys.platform == "win32" else None, upx=False)
