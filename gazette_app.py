#!/usr/bin/env python3
"""
Gazette Downloader: a small web page that runs on THIS computer and drives indian_state_gazette_platform.py.

Nothing is hosted online and no files pass through anyone else's server: the page is served at
http://127.0.0.1 (this computer only), the scraper runs here, and the PDFs are saved to a folder here.

Normally this runs as the packaged "Gazette Downloader" app (built by build/gazette.spec).
It also runs from source with:  python3 gazette_app.py

Flags used by the packaged app:
  --run-scraper ARGS...   run the bundled scraper with ARGS (how the app starts each state's download)
  --self-test             load the state list and start the scraper once; exit code 0 means it works
"""
from __future__ import annotations

import collections
import datetime as dt
import importlib.util
import json
import os
import re
import secrets
import subprocess
import tempfile
import urllib.request
import sys
import threading
import time
import webbrowser

import gazette_ocr
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Dict, List, Optional
from urllib.parse import parse_qs, urlparse

FROZEN = bool(getattr(sys, "frozen", False))  # True inside the packaged app
HERE = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))
SCRAPER = Path(os.environ.get("GAZETTE_SCRAPER", HERE / "indian_state_gazette_platform.py"))
INSTANCE_FILE = Path(tempfile.gettempdir()) / "gazette_downloader_instance.json"
IDLE_EXIT_SECONDS = 180  # quit this long after the page was last open, unless a download is running
LAST_PING = time.time()
NEEDS_CHROME = {"kerala": "Needs Google Chrome installed on this computer."}
DEFAULT_OUT = Path.home() / "Gazette Downloads"
TOKEN = secrets.token_urlsafe(24)  # the page gets it; anything else calling the API does not
PORT = 0

OK_LINE = re.compile(r"\[(?:IA |VERIFY )?OK\s*\]")
FAIL_LINE = re.compile(r"\[(?:IA |VERIFY )?FAIL\]")
TOTAL_LINE = re.compile(r"Total new PDFs downloaded\s*:\s*(\d+)")
VERIFY_LINE = re.compile(r"\[VERIFY\] RESULT (\w+)")
MISSING_LINE = re.compile(r"\[MISSING COUNT\] .*: (\d+)")
MISSING_REPORT = "missing_report.csv"
ARCHIVE_NOTES = {
    "andaman": "Online copies exist only for 2018 and from March 2026.",
    "arunachal": "Portal unavailable; copies come from Internet Archive, which ends in December 2025.",
    "mizoram": "Internet Archive backup stops in January 2024.",
    "bihar": "Internet Archive backup stops in 2018.",
    "manipur": "This portal starts in August 2025; earlier dates come from Internet Archive.",
    "uttarakhand": "The official site is very slow, so copies come from Internet Archive first.",
    "rajasthan": "The official site lists documents but offers no downloads; copies come from Internet Archive and are checked against that list.",
}


# ---------------------------------------------------------------------------
# State list, read from the scraper itself so the page never falls out of step with it
# ---------------------------------------------------------------------------
def load_states() -> List[Dict[str, str]]:
    spec = importlib.util.spec_from_file_location("gazette_platform", SCRAPER)
    mod = importlib.util.module_from_spec(spec)  # type: ignore[arg-type]
    sys.modules["gazette_platform"] = mod  # dataclasses look the module up while it loads
    spec.loader.exec_module(mod)  # type: ignore[union-attr]
    ia_first = getattr(mod, "IA_FIRST_STATES", set())
    out = []
    for prof in mod.PORTAL_REGISTRY.values():
        note = ARCHIVE_NOTES.get(prof.key, "") or NEEDS_CHROME.get(prof.key, "")
        if prof.key in ia_first and not note:
            note = "Official portal unavailable; copies come from Internet Archive."
        out.append({"key": prof.key, "name": prof.name, "archive": prof.key in ia_first,
                    "chrome": prof.key in NEEDS_CHROME, "note": note})
    for s in out:
        if s["key"] == "central" and not s["note"]:
            s["note"] = "The central gazette (Union ministries). Large: dozens of notifications a day."
    # The Gazette of India goes first, ahead of the states and UTs.
    return sorted(out, key=lambda s: (s["key"] != "central", s["name"]))


# ---------------------------------------------------------------------------
# Download job: one scraper process per state, one after another
# ---------------------------------------------------------------------------
class Job:
    def __init__(self, states: List[Dict[str, str]], date_from: str, date_to: str, include_all: bool, out_dir: Path,
                 ocr: bool = True):
        self.id = secrets.token_hex(6)
        self.date_from, self.date_to, self.include_all, self.out_dir = date_from, date_to, include_all, out_dir
        self.ocr = ocr
        self.stop_event = threading.Event()
        self.claimed: set = set()  # files already handed to a state's text-recognition step
        self.states = [{"key": s["key"], "name": s["name"], "status": "waiting", "files": 0, "failed": 0, "check": "", "activity": "", "ocr_pages": 0, "ocr_files": 0,
                        "ocr_failed": 0, "ocr_skipped": 0, "missing": 0} for s in states]
        self.log: collections.deque = collections.deque(maxlen=4000)
        self.log_start = 0  # line number of log[0]
        self.status = "running"
        self.proc: Optional[subprocess.Popen] = None
        self.stop_requested = False
        self.started = time.time()
        self.lock = threading.Lock()

    def add_log(self, line: str) -> None:
        with self.lock:
            if len(self.log) == self.log.maxlen:
                self.log_start += 1
            self.log.append(line.rstrip("\n"))

    def snapshot(self, since: int) -> Dict[str, object]:
        with self.lock:
            first = max(since, self.log_start)
            lines = list(self.log)[first - self.log_start:]
            return {
                "id": self.id, "status": self.status, "states": [dict(s) for s in self.states],
                "out_dir": str(self.out_dir), "from": self.date_from, "to": self.date_to,
                "include_all": self.include_all, "ocr": self.ocr, "log": lines, "next": first + len(lines),
                "elapsed": int(time.time() - self.started),
            }

    def run(self) -> None:
        env = dict(os.environ, PYTHONUNBUFFERED="1", PYTHONIOENCODING="utf-8", PYTHONUTF8="1")
        for st in self.states:
            if self.stop_requested:
                st["status"] = "skipped"
                continue
            st["status"] = "running"
            started = time.time()
            cmd = scraper_command() + ["--state", st["key"], "--from-date", self.date_from,
                   "--to-date", self.date_to, "--output-dir", str(self.out_dir)]
            if self.include_all:
                cmd.append("--include-all")
            self.add_log(f"===== {st['name']} =====")
            try:
                self.proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                             text=True, encoding="utf-8", errors="replace", bufsize=1, env=env,
                                             cwd=str(self.out_dir), creationflags=NO_WINDOW)
                assert self.proc.stdout is not None
                for line in self.proc.stdout:
                    self.add_log(line)
                    act = activity_text(line)
                    if act:
                        st["activity"] = act
                    if OK_LINE.search(line):
                        st["files"] += 1
                    elif FAIL_LINE.search(line):
                        st["failed"] += 1
                    m = TOTAL_LINE.search(line)
                    if m:
                        st["files"] = int(m.group(1))
                    v = VERIFY_LINE.search(line)
                    if v:
                        st["check"] = v.group(1).lower()
                    mm = MISSING_LINE.search(line)
                    if mm:
                        st["missing"] = int(mm.group(1))
                code = self.proc.wait()
            except Exception as e:  # the scraper could not be started at all
                self.add_log(f"[APP] Could not run the downloader: {e}")
                code = -1
            if self.stop_requested:
                st["status"] = "stopped"
                continue
            if self.ocr:
                self.make_searchable(st, started)
            st["status"] = "done" if code == 0 else "error"
        self.proc = None
        self.status = "stopped" if self.stop_requested else "finished"

    def make_searchable(self, st: Dict[str, object], started: float) -> None:
        """Add a text layer to the files this state just downloaded, where they lack usable text."""
        files = []
        for d, _, names in os.walk(self.out_dir):
            for n in names:
                if n.lower().endswith(".pdf"):
                    p = Path(d) / n
                    try:
                        if p not in self.claimed and p.stat().st_mtime >= started - 1:
                            files.append(p)
                    except OSError:
                        pass
        self.claimed.update(files)
        if not files:
            return
        st["status"] = "ocr"
        st["activity"] = "Checking which files need text recognition"
        langs = "eng"  # English only: other scripts are left as published (see gazette_ocr.looks_english)

        def log(line: str) -> None:
            self.add_log("    " + line)
            if line.startswith("[OCR FAIL]"):
                st["ocr_failed"] = int(st["ocr_failed"]) + 1
            elif line.startswith("[OCR SKIP]"):
                st["ocr_skipped"] = int(st["ocr_skipped"]) + 1
            elif line.startswith("[OCR OK]"):
                m = re.search(r"\] (.+?): (\d+) page", line)
                if m:
                    st["ocr_files"] = int(st["ocr_files"]) + 1
                    st["ocr_pages"] = int(st["ocr_pages"]) + int(m.group(2))
            elif line.startswith("[OCR] ") and ": " in line and " of " in line:
                st["activity"] = "Reading scanned pages: " + line[6:].split(":")[0]
            elif line.startswith("[OCR] "):
                st["activity"] = line[6:]

        def progress(k: int, n: int, done: int) -> None:
            st["activity"] = f"Checked {k} of {n} files"

        try:
            gazette_ocr.ocr_files(sorted(files), langs, log=log, index_csv=self.out_dir / "ocr_index.csv",
                                  stop=self.stop_event, progress=progress, english_only=True)
        except Exception as e:
            self.add_log(f"    [OCR FAIL] Text recognition stopped: {e}")

    def stop(self) -> None:
        self.stop_requested = True
        self.stop_event.set()
        if self.proc and self.proc.poll() is None:
            self.proc.terminate()


NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)  # Windows: no black window per state


FILE_NAME = re.compile(r"\]\s+(\S+\.pdf)", re.I)
STEP_LINE = re.compile(r"^\s*\[(?:[A-Z][\w &.-]*)\]\s+(.+)$")


def activity_text(line: str) -> str:
    """A short, plain description of what the scraper is doing, shown under the state's name."""
    if OK_LINE.search(line):
        m = FILE_NAME.search(line)
        return f"Saved {m.group(1)}" if m else "Saving files"
    if "[STAGE 1]" in line:
        return "Connecting to the gazette website"
    if "[STAGE 4]" in line or "Searching" in line:
        return "Looking for gazettes in your dates"
    m = STEP_LINE.match(line)
    if m and ("listed" in line or "found" in line.lower()):
        return m.group(1).strip()[:90]
    return ""


def scraper_command() -> List[str]:
    if FROZEN:  # the app file itself runs the bundled scraper when given --run-scraper
        return [sys.executable, "--run-scraper"]
    return [sys.executable, "-u", str(SCRAPER)]


def run_scraper(args: List[str]) -> None:
    # The packaged app ignores PYTHONUNBUFFERED / PYTHONIOENCODING, so set both here: without this the
    # page sees no progress until a state finishes, and Windows fails on the scraper's non-ASCII output.
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)  # type: ignore[union-attr]
        except Exception:
            pass
    if args == ["--print-check"]:  # used by --self-test: proves live, non-ASCII output reaches the app
        print("print-check \u2022 \u20b9 ok")
        return
    sys.argv = [str(SCRAPER)] + args
    import runpy
    runpy.run_path(str(SCRAPER), run_name="__main__")


JOB: Optional[Job] = None
STATES: List[Dict[str, str]] = []


def clean_path(raw: object) -> Path:
    """Accept what people paste: surrounding quotes or spaces, ~, or a relative name (put under home)."""
    text = str(raw or "").strip().strip("\"'\u2018\u2019\u201c\u201d").strip()
    out = Path(text).expanduser() if text else DEFAULT_OUT
    return out if out.is_absolute() else Path.home() / out


def google_drive_folder() -> Optional[str]:
    """The 'My Drive' folder of Google Drive for desktop, if it is installed."""
    cands: List[Path] = []
    if sys.platform == "darwin":
        cands = sorted((Path.home() / "Library" / "CloudStorage").glob("GoogleDrive-*/My Drive"))
    elif os.name == "nt":
        for letter in "GHIJKLMNOPQRSTUVWXYZDEF":
            cands.append(Path(f"{letter}:/My Drive"))
    for c in cands:
        try:
            if c.is_dir():
                return str(c / "Gazettes")
        except OSError:
            continue
    return None


def choose_folder() -> Optional[str]:
    """Show the system's own folder picker. Returns None if the person cancels."""
    try:
        if sys.platform == "darwin":
            r = subprocess.run(["osascript", "-e", 'POSIX path of (choose folder with prompt "Save gazettes in:")'],
                               capture_output=True, text=True, timeout=600)
            return r.stdout.strip() or None
        if os.name == "nt":
            ps = ("Add-Type -AssemblyName System.Windows.Forms;"
                  "$o=New-Object System.Windows.Forms.Form -Property @{TopMost=$true};"
                  "$f=New-Object System.Windows.Forms.FolderBrowserDialog;$f.Description='Save gazettes in:';"
                  "if($f.ShowDialog($o) -eq 'OK'){[Console]::Out.Write($f.SelectedPath)}")
            r = subprocess.run(["powershell", "-NoProfile", "-STA", "-Command", ps], capture_output=True, text=True,
                               timeout=600, creationflags=NO_WINDOW)
            return r.stdout.strip() or None
        r = subprocess.run(["zenity", "--file-selection", "--directory"], capture_output=True, text=True, timeout=600)
        return r.stdout.strip() or None
    except Exception:
        return None


def open_folder(path: Path) -> None:
    """Open a folder (created if needed) or, for a .csv path, that file in the default app."""
    if path.suffix.lower() == ".csv":
        if not path.exists():
            raise FileNotFoundError(f"{path.name} is not there yet")
    else:
        path.mkdir(parents=True, exist_ok=True)
    if sys.platform == "darwin":
        subprocess.Popen(["open", str(path)])
    elif os.name == "nt":
        os.startfile(str(path))  # type: ignore[attr-defined]
    else:
        subprocess.Popen(["xdg-open", str(path)])


# ---------------------------------------------------------------------------
# HTTP: page + small JSON API, reachable from this computer only
# ---------------------------------------------------------------------------
class Handler(BaseHTTPRequestHandler):
    server_version = "GazetteDownloader/1.0"

    def log_message(self, fmt: str, *args: object) -> None:  # keep the console quiet
        pass

    def _host_ok(self) -> bool:
        # Blocks other websites from reaching this server through DNS tricks: only our own address is accepted.
        return self.headers.get("Host", "") in (f"127.0.0.1:{PORT}", f"localhost:{PORT}")

    def _api_ok(self) -> bool:
        return self._host_ok() and secrets.compare_digest(self.headers.get("X-Token", ""), TOKEN)

    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code: int, obj: object) -> None:
        self._send(code, json.dumps(obj).encode("utf-8"), "application/json; charset=utf-8")

    def _body(self) -> Dict[str, object]:
        n = int(self.headers.get("Content-Length") or 0)
        try:
            return json.loads(self.rfile.read(min(n, 100_000)) or b"{}")
        except ValueError:
            return {}

    def do_GET(self) -> None:
        if not self._host_ok():
            return self._send(403, b"Forbidden", "text/plain")
        url = urlparse(self.path)
        if url.path == "/alive":
            return self._send(200, b"gazette-downloader", "text/plain")
        if url.path in ("/", "/index.html"):
            page = PAGE.replace("__TOKEN__", TOKEN).replace("__DEFAULT_OUT__", json.dumps(str(DEFAULT_OUT)))
            return self._send(200, page.encode("utf-8"), "text/html; charset=utf-8")
        if not self._api_ok():
            return self._json(403, {"error": "forbidden"})
        if url.path == "/api/states":
            return self._json(200, {"states": STATES, "drive": google_drive_folder()})
        if url.path == "/api/ping":
            global LAST_PING
            LAST_PING = time.time()
            return self._json(200, {"ok": True})
        if url.path == "/api/job":
            if JOB is None:
                return self._json(200, {"status": "idle"})
            since = int((parse_qs(url.query).get("since") or ["0"])[0] or 0)
            return self._json(200, JOB.snapshot(since))
        self._json(404, {"error": "not found"})

    def do_POST(self) -> None:
        global JOB
        if not self._api_ok():
            return self._json(403, {"error": "forbidden"})
        url = urlparse(self.path)
        body = self._body()
        if url.path == "/api/start":
            if JOB is not None and JOB.status == "running":
                return self._json(409, {"error": "A download is already running."})
            keys = [str(k) for k in (body.get("states") or [])]
            chosen = [s for s in STATES if s["key"] in keys]
            if not chosen:
                return self._json(400, {"error": "Pick at least one state."})
            try:
                d_from = dt.date.fromisoformat(str(body.get("from")))
                d_to = dt.date.fromisoformat(str(body.get("to")))
            except ValueError:
                return self._json(400, {"error": "Enter both dates."})
            if d_to < d_from:
                return self._json(400, {"error": "The end date is before the start date."})
            if d_to > dt.date.today() + dt.timedelta(days=1):
                return self._json(400, {"error": "The end date is in the future."})
            out = clean_path(body.get("out"))
            if not out.is_absolute():
                out = Path.home() / out
            try:
                out.mkdir(parents=True, exist_ok=True)
            except OSError as e:
                return self._json(400, {"error": f"Cannot use that folder: {e}"})
            JOB = Job(chosen, d_from.isoformat(), d_to.isoformat(), bool(body.get("include_all")), out,
                      ocr=bool(body.get("ocr", True)))
            threading.Thread(target=JOB.run, daemon=True).start()
            return self._json(200, {"id": JOB.id})
        if url.path == "/api/stop":
            if JOB is not None:
                JOB.stop()
            return self._json(200, {"ok": True})
        if url.path == "/api/open":
            target = JOB.out_dir if JOB is not None else clean_path(body.get("out"))
            if body.get("file") == "missing":
                target = Path(target) / MISSING_REPORT
            try:
                open_folder(target)
            except Exception as e:
                return self._json(500, {"error": str(e)})
            return self._json(200, {"ok": True})
        if url.path == "/api/choose":
            return self._json(200, {"path": choose_folder()})
        if url.path == "/api/quit":
            if JOB is not None:
                JOB.stop()
            self._json(200, {"ok": True})
            threading.Thread(target=self.server.shutdown, daemon=True).start()
            return
        self._json(404, {"error": "not found"})


PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Gazette Downloader</title>
<style>
  :root { --ink:#1d2433; --muted:#5d6779; --line:#dfe3ea; --bg:#f5f6f8; --card:#fff; --accent:#1f5fbf; --accent-ink:#fff;
          --ok:#1d7a46; --warn:#a4620a; --bad:#b3261e; }
  * { box-sizing:border-box; }
  body { margin:0; font:15px/1.5 -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; color:var(--ink); background:var(--bg); }
  main { max-width:880px; margin:0 auto; padding:28px 20px 60px; }
  h1 { font-size:24px; margin:0 0 4px; }
  .sub { color:var(--muted); margin:0 0 22px; }
  section { background:var(--card); border:1px solid var(--line); border-radius:10px; padding:18px 20px; margin-bottom:14px; }
  h2 { font-size:15px; margin:0 0 10px; display:flex; align-items:center; gap:8px; }
  h2 .n { display:inline-grid; place-items:center; width:22px; height:22px; border-radius:50%; background:var(--ink); color:#fff; font-size:12px; }
  .row { display:flex; gap:10px; flex-wrap:wrap; align-items:center; }
  input[type=text], input[type=date], input[type=search] { font:inherit; padding:7px 10px; border:1px solid var(--line); border-radius:7px; background:#fff; color:var(--ink); }
  input[type=search] { flex:1; min-width:180px; }
  button { font:inherit; border:1px solid var(--line); background:#fff; color:var(--ink); border-radius:7px; padding:7px 12px; cursor:pointer; }
  button:hover { border-color:#b9c0cc; }
  button.primary { background:var(--accent); color:var(--accent-ink); border-color:var(--accent); font-weight:600; padding:11px 22px; font-size:16px; }
  button.primary:disabled { opacity:.5; cursor:not-allowed; }
  button.danger { color:var(--bad); }
  .states { display:grid; grid-template-columns:repeat(auto-fill, minmax(200px, 1fr)); gap:2px 12px; max-height:300px; overflow:auto; margin-top:10px; padding:4px; border:1px solid var(--line); border-radius:7px; }
  .states label { display:flex; gap:8px; align-items:flex-start; padding:5px 6px; border-radius:5px; cursor:pointer; }
  .states label:hover { background:#f1f4f9; }
  .tag { font-size:11px; color:var(--warn); border:1px solid #ecd3a8; background:#fdf6ea; border-radius:4px; padding:0 5px; margin-left:4px; white-space:nowrap; }
  .hint { color:var(--muted); font-size:13px; margin:8px 0 0; }
  .choice { display:flex; gap:10px; align-items:flex-start; padding:8px 10px; border:1px solid var(--line); border-radius:8px; margin-bottom:8px; cursor:pointer; }
  .choice:has(input:checked) { border-color:var(--accent); background:#f3f7fe; }
  .choice b { display:block; }
  .choice span { color:var(--muted); font-size:13px; }
  #out { flex:1; min-width:260px; }
  .actions { display:flex; gap:12px; align-items:center; margin-top:18px; }
  #err { color:var(--bad); }
  #progress { display:none; }
  table { width:100%; border-collapse:collapse; }
  td { padding:7px 6px; border-bottom:1px solid var(--line); }
  td.num { text-align:right; font-variant-numeric:tabular-nums; }
  .chip { font-size:12px; padding:2px 8px; border-radius:20px; background:#eef0f4; color:var(--muted); }
  .chip.running, .chip.ocr { background:#e6efff; color:var(--accent); }
  b.bad { color:var(--bad); font-weight:600; }
  .chip.done { background:#e4f4ea; color:var(--ok); }
  .chip.error, .chip.stopped { background:#fbe9e7; color:var(--bad); }
  .bar { height:6px; background:#eef0f4; border-radius:6px; overflow:hidden; margin:10px 0 14px; }
  .bar div { height:100%; width:0; background:var(--accent); transition:width .4s; }
  .bar.busy { background:repeating-linear-gradient(90deg,#eef0f4 0 14px,#dfe5f1 14px 28px); background-size:56px 100%; animation:slide 1.2s linear infinite; }
  @keyframes slide { to { background-position:56px 0; } }
  .hint.act { margin:3px 0 0; color:var(--muted); font-size:13px; word-break:break-all; }
  pre { background:#11151c; color:#d7dde8; padding:12px; border-radius:8px; max-height:320px; overflow:auto; font-size:12px; white-space:pre-wrap; display:none; }
  .summary { font-weight:600; }
  footer { color:var(--muted); font-size:12px; margin-top:24px; }
</style>
</head>
<body>
<main>
  <h1>Gazette Downloader</h1>
  <p class="sub">Downloads official State and UT gazette PDFs to this computer. Nothing is uploaded anywhere.</p>

  <form id="form">
    <section>
      <h2><span class="n">1</span>Which states?</h2>
      <div class="row">
        <input type="search" id="filter" placeholder="Type to find a state" aria-label="Find a state">
        <button type="button" id="all">Select all</button>
        <button type="button" id="none">Clear</button>
      </div>
      <div class="states" id="states" role="group" aria-label="States"></div>
      <p class="hint"><span class="tag">archive copy</span> marks states whose official site cannot be used right now, so copies come from Internet Archive instead. <span class="tag">needs Chrome</span> means that state only works if Google Chrome is installed.</p>
    </section>

    <section>
      <h2><span class="n">2</span>Which dates?</h2>
      <div class="row">
        <label>From <input type="date" id="from" required></label>
        <label>To <input type="date" id="to" required></label>
        <button type="button" data-range="7">Last 7 days</button>
        <button type="button" data-range="30">Last 30 days</button>
        <button type="button" data-range="year">This year</button>
      </div>
      <p class="hint">Gazettes are dated by publication. Long ranges across many states can take hours and use a lot of disk space.</p>
    </section>

    <section>
      <h2><span class="n">3</span>What to download?</h2>
      <label class="choice"><input type="radio" name="scope" value="gov" checked>
        <div><b>Government notifications only (recommended)</b><span>Acts, bills, rules, regulations, commencement notifications and other notices issued by the state. Leaves out name, surname, religion and gender changes, affidavits and private advertisements.</span></div></label>
      <label class="choice"><input type="radio" name="scope" value="all">
        <div><b>Everything</b><span>Every gazette the site lists, private notices included. Some states publish thousands of these a month.</span></div></label>
      <label class="choice tick"><input type="checkbox" id="ocr" checked>
        <div><b>Make scanned English gazettes searchable</b><span>Some states publish scanned pages with no text (Odisha, Sikkim, Telangana and others). This reads the English ones and adds hidden, searchable text. The pages look the same and files grow only slightly. Scans in Hindi and other languages are left as they are. Adds roughly 1 to 2 seconds per scanned page.</span></div></label>
    </section>

    <section>
      <h2><span class="n">4</span>Where to save?</h2>
      <div class="row">
        <input type="text" id="out" aria-label="Save folder">
        <button type="button" id="choose">Choose folder…</button>
        <button type="button" id="drive" style="display:none">Google Drive</button>
        <button type="button" id="openFolder">Open folder</button>
      </div>
      <p class="hint">Files are sorted into a folder per state and year, with a spreadsheet index (gazette_master_index.csv). To save straight to Google Drive, install Google Drive for desktop and use the Google Drive button.</p>
    </section>

    <div class="actions">
      <button type="submit" class="primary" id="start">Start download</button>
      <span id="err" role="alert"></span>
    </div>
  </form>

  <section id="progress" aria-live="polite">
    <h2 id="ptitle">Downloading</h2>
    <div class="bar"><div id="barfill"></div></div>
    <table><tbody id="ptable"></tbody></table>
    <p class="hint" id="missingNote" style="display:none"></p>
    <div class="actions">
      <button type="button" class="danger" id="stop">Stop</button>
      <button type="button" id="open2">Open folder</button>
      <button type="button" id="openMissing" style="display:none">See what's missing</button>
      <button type="button" id="again" style="display:none">New download</button>
      <button type="button" id="toggleLog">Show details</button>
    </div>
    <pre id="log"></pre>
  </section>

  <footer>Runs on this computer only. You can close this page while a download runs; it carries on, and opening Gazette Downloader again brings the page back. When nothing is downloading, the downloader closes by itself a few minutes after this page is closed. <a href="#" id="quit">Quit now</a></footer>
</main>
<script>
const TOKEN = "__TOKEN__";
const DEFAULT_OUT = __DEFAULT_OUT__;
const $ = s => document.querySelector(s);
const esc = t => String(t).replace(/[&<>"]/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;","\"":"&quot;"})[c]);
const api = (path, opts={}) => fetch(path, {...opts, headers:{"X-Token":TOKEN, "Content-Type":"application/json"}}).then(r => r.json().then(j => ({ok:r.ok, ...j})));
let STATES = [], logNext = 0, timer = null;

function iso(d){ return d.toISOString().slice(0,10); }
function setRange(r){
  const t = new Date(); t.setMinutes(t.getMinutes() - t.getTimezoneOffset());
  const f = new Date(t);
  if (r === "year") f.setMonth(0, 1); else f.setDate(f.getDate() - Number(r) + 1);
  $("#from").value = iso(f); $("#to").value = iso(t);
}
function renderStates(){
  const q = $("#filter").value.trim().toLowerCase();
  $("#states").innerHTML = "";
  for (const s of STATES){
    const lab = document.createElement("label");
    lab.style.display = (!q || s.name.toLowerCase().includes(q)) ? "" : "none";
    lab.title = s.note || "";
    const cb = document.createElement("input"); cb.type = "checkbox"; cb.value = s.key; cb.checked = !!s.checked;
    cb.addEventListener("change", () => { s.checked = cb.checked; });
    const span = document.createElement("span"); span.textContent = s.name;
    if (s.archive){ const t = document.createElement("span"); t.className = "tag"; t.textContent = "archive copy"; span.appendChild(t); }
    if (s.chrome){ const t = document.createElement("span"); t.className = "tag"; t.textContent = "needs Chrome"; span.appendChild(t); }
    lab.append(cb, span); $("#states").appendChild(lab);
  }
}
function showProgress(on){
  $("#form").style.display = on ? "none" : ""; $("#progress").style.display = on ? "block" : "none";
}
function poll(){
  api("/api/job?since=" + logNext).then(j => {
    if (j.status === "idle") return;
    showProgress(true);
    const rows = j.states.map(s => {
      const label = {waiting:"Waiting", running:"Downloading", ocr:"Making searchable", done:"Done", error:"Problem", stopped:"Stopped", skipped:"Skipped"}[s.status] || s.status;
      const check = s.check === "incomplete" ? " · some files missing, see details" : (s.check === "complete" ? " · checked against the official list" : "");
      let ocrNote = s.ocr_pages ? ` · ${s.ocr_pages} scanned page${s.ocr_pages===1?"":"s"} made searchable` : "";
      if (s.missing) ocrNote += ` · <b class="bad">${s.missing} known gazette${s.missing===1?"":"s"} not saved, see the missing list</b>`;
      if (s.ocr_failed) ocrNote += ` · <b class="bad">${s.ocr_failed} file${s.ocr_failed===1?"":"s"} could not be read, see details</b>`;
      const act = (s.status === "running" || s.status === "ocr") && s.activity ? `<div class="hint act">${esc(s.activity)}</div>` : "";
      return `<tr><td>${s.name}</td><td><span class="chip ${s.status}">${label}</span><span class="hint">${check}${ocrNote}</span>${act}</td><td class="num">${s.files} file${s.files===1?"":"s"}</td></tr>`;
    }).join("");
    $("#ptable").innerHTML = rows;
    const finished = j.states.filter(s => ["done","error","stopped","skipped"].includes(s.status)).length;
    const running = j.states.some(s => s.status === "running" || s.status === "ocr");
    $("#barfill").style.width = Math.max(100 * finished / j.states.length, running ? 4 : 0) + "%";
    $("#barfill").parentNode.classList.toggle("busy", j.status === "running");
    const total = j.states.reduce((a, s) => a + s.files, 0);
    if (j.log.length){ const pre = $("#log"); pre.textContent += j.log.join("\n") + "\n"; pre.scrollTop = pre.scrollHeight; }
    logNext = j.next;
    if (j.status === "running"){
      $("#ptitle").textContent = `Working on state ${Math.min(finished + 1, j.states.length)} of ${j.states.length} · ${total} file${total===1?"":"s"} saved so far`;
      timer = setTimeout(poll, 1200);
    } else {
      $("#ptitle").textContent = (j.status === "stopped" ? "Stopped. " : "Finished. ") + `${total} files saved to ${j.out_dir}`;
      const missing = j.states.reduce((a, s) => a + (s.missing || 0), 0);
      $("#missingNote").style.display = missing ? "" : "none";
      $("#missingNote").textContent = `${missing} gazette${missing===1?" is":"s are"} known to exist but ${missing===1?"was":"were"} not saved: downloads that failed, and gaps in the gazette numbers. They are listed in ${"missing_report.csv"} in your folder, with links where the site gave one.`;
      $("#openMissing").style.display = missing ? "" : "none";
      $("#stop").style.display = "none"; $("#again").style.display = "";
    }
  }).catch(() => { $("#ptitle").textContent = "Lost contact with the downloader. Is its window still open?"; });
}

api("/api/states").then(j => { STATES = j.states || []; renderStates();
  if (j.drive){ const b = $("#drive"); b.style.display = ""; b.title = j.drive; b.onclick = () => { $("#out").value = j.drive; }; } });
$("#choose").onclick = () => { $("#choose").disabled = true; api("/api/choose", {method:"POST", body:"{}"}).then(j => { $("#choose").disabled = false; if (j.path) $("#out").value = j.path; }); };
$("#out").value = DEFAULT_OUT;
setRange(30);
$("#filter").addEventListener("input", renderStates);
$("#all").onclick = () => { STATES.forEach(s => { if (!$("#filter").value || s.name.toLowerCase().includes($("#filter").value.toLowerCase())) s.checked = true; }); renderStates(); };
$("#none").onclick = () => { STATES.forEach(s => s.checked = false); renderStates(); };
document.querySelectorAll("[data-range]").forEach(b => b.onclick = () => setRange(b.dataset.range));
$("#openFolder").onclick = () => api("/api/open", {method:"POST", body:JSON.stringify({out:$("#out").value})});
$("#open2").onclick = () => api("/api/open", {method:"POST", body:"{}"});
$("#openMissing").onclick = () => api("/api/open", {method:"POST", body:JSON.stringify({file:"missing"})});
$("#toggleLog").onclick = () => { const p = $("#log"); const on = p.style.display !== "block"; p.style.display = on ? "block" : "none"; $("#toggleLog").textContent = on ? "Hide details" : "Show details"; };
$("#stop").onclick = () => { if (confirm("Stop the download? Files already saved are kept.")) api("/api/stop", {method:"POST", body:"{}"}); };
$("#again").onclick = () => { showProgress(false); $("#stop").style.display = ""; $("#again").style.display = "none"; $("#openMissing").style.display = "none"; $("#missingNote").style.display = "none"; $("#log").textContent = ""; logNext = 0; };
$("#quit").onclick = e => { e.preventDefault(); if (confirm("Quit the downloader? Any download in progress stops.")) api("/api/quit", {method:"POST", body:"{}"}).then(() => { document.body.innerHTML = "<main><h1>Downloader closed</h1><p class='sub'>You can close this tab. Open Gazette Downloader again whenever you need it.</p></main>"; }); };
$("#form").addEventListener("submit", e => {
  e.preventDefault(); $("#err").textContent = "";
  const states = STATES.filter(s => s.checked).map(s => s.key);
  if (!states.length){ $("#err").textContent = "Pick at least one state."; return; }
  const body = {states, from:$("#from").value, to:$("#to").value, include_all: document.querySelector("input[name=scope]:checked").value === "all", ocr: $("#ocr").checked, out:$("#out").value};
  $("#start").disabled = true;
  api("/api/start", {method:"POST", body:JSON.stringify(body)}).then(j => {
    $("#start").disabled = false;
    if (!j.ok){ $("#err").textContent = j.error || "Could not start."; return; }
    logNext = 0; $("#log").textContent = ""; $("#stop").style.display = ""; $("#again").style.display = "none"; poll();
  });
});
poll();
setInterval(() => api("/api/ping"), 15000); api("/api/ping");
</script>
</body>
</html>
"""


def quiet_output() -> None:
    """The packaged app has no console window, so send messages to a log file instead."""
    if sys.stdout is None or sys.stderr is None:
        log = open(Path(tempfile.gettempdir()) / "gazette_downloader_log.txt", "a", encoding="utf-8", buffering=1)
        sys.stdout = sys.stdout or log
        sys.stderr = sys.stderr or log


def existing_instance() -> Optional[str]:
    """If the downloader is already running, return its address so a second launch just reopens the page."""
    try:
        info = json.loads(INSTANCE_FILE.read_text(encoding="utf-8"))
        url = f"http://127.0.0.1:{int(info['port'])}/"
        with urllib.request.urlopen(url + "alive", timeout=2) as r:
            if r.read() == b"gazette-downloader":
                return url
    except Exception:
        pass
    return None


def idle_watch(server: ThreadingHTTPServer) -> None:
    while True:
        time.sleep(20)
        busy = JOB is not None and JOB.status == "running"
        if not busy and time.time() - LAST_PING > IDLE_EXIT_SECONDS:
            print("No page open and nothing downloading, so closing.")
            server.shutdown()
            return


def self_test() -> int:
    states = load_states()
    print(f"{len(states)} states loaded")
    r = subprocess.run(scraper_command() + ["--help"], capture_output=True, text=True, encoding="utf-8",
                       errors="replace", creationflags=NO_WINDOW, timeout=300)
    p = subprocess.run(scraper_command() + ["--print-check"], capture_output=True, encoding="utf-8",
                       errors="strict", creationflags=NO_WINDOW, timeout=120)
    print("print check:", p.returncode, p.stdout.strip(), p.stderr[-500:])
    ok = (r.returncode == 0 and "--from-date" in r.stdout and len(states) >= 30
          and p.returncode == 0 and "print-check \u2022 \u20b9 ok" in p.stdout)
    print(r.stdout[-400:], r.stderr[-2000:])
    print("SELF-TEST", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def ocr_test(pdf: Path, word: str) -> int:
    """Packaged-app check: OCR a scanned test page with the bundled Tesseract and find WORD in the result."""
    import pypdfium2 as pdfium
    totals = gazette_ocr.ocr_files([pdf], "eng", log=print)
    doc = pdfium.PdfDocument(str(pdf))
    text = " ".join(doc[i].get_textpage().get_text_range() for i in range(len(doc)))
    ok = totals["ocr_pages"] >= 1 and word.lower() in text.lower()
    print("OCR text:", text.strip()[:200])
    print("OCR-TEST", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def main() -> None:
    global PORT, STATES
    quiet_output()
    if len(sys.argv) > 1 and sys.argv[1] == "--run-scraper":
        return run_scraper(sys.argv[2:])
    if not SCRAPER.exists():
        sys.exit(f"Cannot find the downloader script next to this file: {SCRAPER}")
    if len(sys.argv) > 1 and sys.argv[1] == "--self-test":
        sys.exit(self_test())
    if len(sys.argv) > 3 and sys.argv[1] == "--ocr-test":
        sys.exit(ocr_test(Path(sys.argv[2]), sys.argv[3]))
    running = existing_instance()
    if running:
        webbrowser.open(running)
        return
    print("Loading the list of states ...")
    STATES = load_states()
    server = None
    for port in range(8765, 8800):
        try:
            server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            PORT = port
            break
        except OSError:
            continue
    if server is None:
        sys.exit("No free local port between 8765 and 8799.")
    url = f"http://127.0.0.1:{PORT}/"
    try:
        INSTANCE_FILE.write_text(json.dumps({"port": PORT, "pid": os.getpid()}), encoding="utf-8")
    except OSError:
        pass
    print(f"\nGazette Downloader is running at {url}")
    print("Your browser should open by itself. If it does not, copy that address into it.\n")
    if not os.environ.get("GAZETTE_NO_BROWSER"):
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    threading.Thread(target=idle_watch, args=(server,), daemon=True).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        if JOB is not None:
            JOB.stop()
        server.server_close()
        try:
            INSTANCE_FILE.unlink()
        except OSError:
            pass
        print("Gazette Downloader stopped.")


if __name__ == "__main__":
    main()
