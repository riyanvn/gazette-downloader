# Gazette Downloader

Downloads official State and Union Territory e-Gazette PDFs to your own computer. 

**To use it, go to the download page:** https://riyanvn.github.io/gazette-downloader/

## What's in this repository

| File | What it is |
|---|---|
| `indian_state_gazette_platform.py` | The scraper. It can be run on its own from a terminal (`python indian_state_gazette_platform.py --help`). |
| `gazette_ocr.py` | Adds a searchable text layer to scanned pages. The app uses it in English-only mode (scanned pages in other languages are left as published). From the command line it can also handle other languages and Hindi in old non-Unicode fonts. Runs inside the app after each state, or on its own (`python gazette_ocr.py --state hp FOLDER`). Needs Tesseract when run from source. |
| `gazette_app.py` | The app: a page that opens in the browser and runs the scraper on the same computer. |
| `build_cfg/` | The recipe and icon used to package the app for Windows and Mac. |
| `.github/workflows/build.yml` | Builds the Windows and Mac apps on GitHub and publishes them as a release. |
| `docs/` | The download page. |

## Updating the app

Replace `indian_state_gazette_platform.py` (or edit `gazette_app.py`) and push to `main`. GitHub builds new Windows and Mac versions in about ten minutes and publishes them as the latest release. The download page always points to the latest release, so nobody needs a new link.

To rebuild without changing anything, open the **Actions** tab, choose **Build apps**, and press **Run workflow**.

## Running from source

```
pip install -r requirements.txt
python gazette_app.py
```
