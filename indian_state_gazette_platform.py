#!/usr/bin/env python3
"""
Unified Indian State & UT e-Gazette Scraper Platform (v5.1 — 12 Portals + Private-Gazette-Only Exclusion)
===========================================================================================
Interactive 4-Stage CLI Platform supporting 12 Indian State/UT Gazette Portals.

Content rule (default mode, interactive choice [1]):
  KEEP every gazette issued by the State/UT Government or any of its departments,
  from every Government Press. DROP only private gazette matter: personal name /
  surname / birthdate / religion / gender changes, individual affidavits, and
  private advertisement parts (e.g. Gujarat Part-II, Maharashtra Part II / भाग दोन,
  Kerala Ordinary Part IV).
Unfiltered mode (--include-all / choice [2]): download everything in range.

Supported Portals (12 States & UTs):
  1.  Gujarat          — https://egazette.gujarat.gov.in/GazettesSearch.aspx
                         All presses and all government parts (I, I-A, I-B, IV, IV-A/B/C, V, VI, IX);
                         default mode drops only Part-II / Part-II Extra (name changes, private notices).
  2.  Punjab           — https://dsa.punjab.gov.in/EGazette/finalreport
                         Filters JSON records for Acts, Bills, Ordinances, Rules, Policies, Guidelines,
                         Amendments, and Government Notifications (excluding personal/court notices).
  3.  Himachal Pradesh — https://rajpatra.hp.gov.in/searchG.aspx
                         Excludes Personal Notifications, Name Changes, Labour Awards, & Exam Date Sheets.
  4.  Kerala           — https://compose.kerala.gov.in/
                         Targets Extraordinary Gazettes (Acts, Ordinances, Bills, S.R.O.s, GOs) and
                         Part I/II; excludes Part III/IV (Legal Heirship & Name/Religion Change ads).
  5.  Uttarakhand      — https://gazettes.uk.gov.in/en/Search/index
  6.  Jammu & Kashmir  — https://rgp.jk.gov.in/gazette.html
  7.  Lakshadweep      — https://lakshadweep.gov.in/document-category/gazatte-notifications/
                         Excludes 'Affidavit from individual' / 'name change' issues.
  8.  Chandigarh       — https://egazette.chd.gov.in/
                         Combines Gazette-No dropdown + notification table category filter + OPENFILE.aspx
                         resolution; excludes 'Tribunal Awards pertaining in Labour Disputes' and
                         'CHANGE OF NAME' / 'Miscellaneous Advertisements'.
  9.  Uttar Pradesh    — https://dpsup.up.gov.in/en/gazette?Gazettelistslug=en-ordinary-gazette&cd=MgA5AA%3D%3D
                         Scrapes Government category notifications across Ordinary & Extraordinary portals
                         via ASP.NET WebForms postbacks.
  10. Sikkim           — https://www.sikkim.gov.in/mygovernment/gazettes
                         Fixes column-mapping bug, downloads actual PDFs, and filters Classification for
                         State Acts/Ordinance, Statutory Rules & Regulations, Orders, Policy Decisions,
                         and Corrigendum/Amendments.
  11. Maharashtra      — https://egazzete.mahaonline.gov.in/Forms/GazetteSearch.aspx
                         Incorporates adaptive control discovery + `wait_for_select_refresh` +
                         `resolve_url_from_row_action`; skips Part II / भाग दोन (Name Change & Misc Notices)
                         and targets Part IV (Acts/Bills/Ordinances), IV-A/B/C, and Part I/I-A.
  12. Assam            — https://dpns.assam.gov.in/document/extraordinary-<YEAR> & weekly-gazette-<YEAR>
                         Unifies Extraordinary and Weekly scrapers using fast `requests` + `BeautifulSoup`
                         across all years in range, parsing `dated_DD-MM-YY` filenames & detail pages.

Usage:
  pip install requests beautifulsoup4 lxml selenium pdfminer.six
  python3 indian_state_gazette_platform.py
  python3 indian_state_gazette_platform.py --state chandigarh --from-date 01-01-2026 --to-date 24-10-2026
  python3 indian_state_gazette_platform.py --include-all   # disable legislative filter if all files wanted
"""

from __future__ import annotations

import argparse
import base64
import concurrent.futures
import csv
import datetime as dt
import hashlib
import html
import io
import os
import re
import shutil
import ssl
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple
from urllib.parse import parse_qs, quote, unquote, urljoin, urlparse, urlunparse

import requests
from bs4 import BeautifulSoup
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

# Optional Selenium imports (loaded lazily when a browser-backed adapter runs)
try:
    from selenium import webdriver
    from selenium.common.exceptions import (
        NoSuchElementException,
        StaleElementReferenceException,
        TimeoutException,
    )
    from selenium.webdriver.chrome.options import Options
    from selenium.webdriver.common.by import By
    from selenium.webdriver.support import expected_conditions as EC
    from selenium.webdriver.support.ui import Select, WebDriverWait

    SELENIUM_AVAILABLE = True
except ImportError:
    SELENIUM_AVAILABLE = False

# Optional PDF text extraction (pdfminer.six or pypdf) for Chandigarh OPENFILE inspection
try:
    from pdfminer.high_level import extract_text as _pdfminer_extract_text
    PDFMINER_AVAILABLE = True
except ImportError:
    _pdfminer_extract_text = None
    PDFMINER_AVAILABLE = False

try:
    from pypdf import PdfReader as _PypdfReader
    PYPDF_AVAILABLE = True
except ImportError:
    _PypdfReader = None
    PYPDF_AVAILABLE = False

PDF_TEXT_AVAILABLE = PDFMINER_AVAILABLE or PYPDF_AVAILABLE


def extract_first_page_pdf_text(pdf_bytes: bytes) -> str:
    if PDFMINER_AVAILABLE and _pdfminer_extract_text is not None:
        try:
            return _pdfminer_extract_text(io.BytesIO(pdf_bytes), maxpages=1) or ""
        except Exception:
            pass
    if PYPDF_AVAILABLE and _PypdfReader is not None:
        try:
            reader = _PypdfReader(io.BytesIO(pdf_bytes))
            if reader.pages:
                return reader.pages[0].extract_text() or ""
        except Exception:
            pass
    return ""


# ============================================================================
# Global Constants & Legislative Filtering Rules
# ============================================================================

DEFAULT_OUTPUT_ROOT = Path.home() / "ASSL"
USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36"
)

MONTH_MAP = {
    "jan": 1, "january": 1,
    "feb": 2, "february": 2,
    "mar": 3, "march": 3,
    "apr": 4, "april": 4,
    "may": 5,
    "jun": 6, "june": 6,
    "jul": 7, "july": 7,
    "aug": 8, "august": 8,
    "sep": 9, "sept": 9, "september": 9,
    "oct": 10, "october": 10,
    "nov": 11, "november": 11,
    "dec": 12, "december": 12,
}

# Gujarat Gazette Parts that contain Legislative & Statutory material:
GUJARAT_ALLOWED_PARTS_REGEX = re.compile(
    r"\b(?:PART[\s\-]*)?(?:IV(?:[\s\-]*[ABC])?|V|VI|I(?:\s*-\s*A)?)(?:\s+EXTRA)?\b",
    re.IGNORECASE,
)

# Gujarat Gazette Parts that carry Name/Surname/Birthdate Changes & Land Acquisition Plot Noise:
# (Note: Rajkot/Vadodara are checked strictly on Press cells in `is_gujarat_legislative_row`
#  so Gandhinagar statutory rules mentioning "Rajkot Municipal Corporation" are never dropped.)
# Gujarat: ONLY exclude Part-II / Part-II Extra (Name/Surname/Birthdate Change & Private Ads).
# KEEP ALL government & departmental parts (Part I, I-A, I-B, IV, IV-A, IV-B, IV-C, V, VI, IX).
GUJARAT_EXCLUDED_ROW_REGEX = re.compile(
    r"\b(?:PART[\s\-]*II\b|PART[\s\-]*2\b|II[\s\-]*EXTRA|"
    r"CHANGE\s+OF\s+NAME|CHANGE\s+IN\s+NAME|NAME\s+CHANGE|SURNAME\s+CHANGE|BIRTH\s*DATE\s+CHANGE)\b",
    re.IGNORECASE,
)

# Maharashtra sections to exclude in default mode (verified live 03-12-2026): only
# "Part two (Change In Name)" and "Part two (Sankirn)" (miscellaneous notices & advertisements).
# "Maharashtra Shasan Rajpatra Part-II" is KEPT: it carries SRA, GST and municipal notifications.
MAHARASHTRA_EXCLUDED_SECTION_REGEX = re.compile(
    r"(?:CHANGE\s*(?:IN|OF)\s*NAME|NAME\s*CHANGE|SANKIRN|संकीर्ण|नाव\s*बदल)",
    re.IGNORECASE,
)

# Chandigarh Categories to exclude in legislative_only mode:
# Chandigarh: ONLY exclude Change of Name & Miscellaneous Private Advertisements
CHANDIGARH_EXCLUDED_CATEGORY_REGEX = re.compile(
    r"(?:Miscellaneous\s+Advertisements|CHANGE\s+OF\s+NAME|CHANGE\s+IN\s+NAME|NAME\s+CHANGE)",
    re.IGNORECASE,
)

# Sikkim Classifications allowed in legislative_only mode:
SIKKIM_ALLOWED_CLASSIFICATION_REGEX = re.compile(
    r"(?:State\s+Acts|Ordinance|Statutory\s+Rules|Regulations|Orders\s+Issued\s+Under|"
    r"Policy\s+Decision|Corrigendum|Amendment|Statutory\s+Committees|Statutory\s+Appointments)",
    re.IGNORECASE,
)

# General cross-state exclusion keywords for non-legislative personal/routine notices
# Cross-state filter: ONLY exclude personal name/surname/birthdate/religion/gender changes & individual name-change affidavits
GENERAL_NOISE_REGEX = re.compile(
    r"\b(?:change\s+of\s+name|change\s+in\s+name|name\s+change|surname\s+change|change\s+of\s+surname|"
    r"affidavit\s+from\s+individual|affidavits\s+regarding\s+name|birth\s*date\s+change|"
    r"change\s+of\s+birth\s*date|date\s+of\s+birth\s+change|change\s+of\s+religion|"
    r"change\s+of\s+gender|change\s+of\s+signature|private\s+advertisement)\b",
    re.IGNORECASE,
)


# Gujarat Part-II (verified live 03-12-2026): ~1,000 issues a month, almost all single private
# name-change notices from the Rajkot press, tagged "This Gazette may contain multiple
# departments/offices". But Part-II also carries GOVERNMENT public notices, e.g. Town Planning
# Officer notices under s.63(1) of the Gujarat Town Planning & Urban Development Act, 1976,
# tagged with a real department (Urban Development, Revenue, Education).
GUJARAT_PART_TWO_REGEX = re.compile(r"\bPART[\s\-]*II\b", re.IGNORECASE)
GUJARAT_GENERIC_DEPT_REGEX = re.compile(r"(?:multiple\s+departments|^\s*$|^\s*other\s*$)", re.IGNORECASE)
# First-page markers of private notices. The private section prints: "Government accepts no
# responsibility as to the authenticity of the contents of the notice since they are based
# entirely on the application/affidavit of the concerned persons".
GUJARAT_PRIVATE_NOTICE_REGEX = re.compile(
    r"(?:accepts\s+no\s+responsibility|application\s*/\s*affidavit|affidavit\s+of\s+the\s+concerned|"
    r"name\s+has\s+been\s+changed|change\s+(?:of|in)\s+name|\(old\s+name\)|\(new\s+name\)|"
    r"નામ\s*બદલ|નામ\s*ફેર|જુનું\s*નામ|નવું\s*નામ)",
    re.IGNORECASE,
)


def gujarat_part_two_status(part_text: str, dept_text: str) -> str:
    """'keep' for non-Part-II or Part-II with a named department; 'check' for generic Part-II."""
    if not GUJARAT_PART_TWO_REGEX.search(part_text or ""):
        return "keep"
    return "check" if GUJARAT_GENERIC_DEPT_REGEX.search(dept_text or "") else "keep"


def pdf_is_private_notice(pdf_bytes: bytes) -> bool:
    """True only when the first page positively reads as a private notice. Unreadable -> False (keep)."""
    if not PDF_TEXT_AVAILABLE:
        return False
    try:
        return bool(GUJARAT_PRIVATE_NOTICE_REGEX.search(extract_first_page_pdf_text(pdf_bytes)))
    except Exception:
        return False


def is_gujarat_legislative_row(row_cells: List[str], link_text: str = "") -> bool:
    """Return False ONLY for Gujarat Part-II / Part-II Extra / Name-Change rows; keep all departmental & legislative parts."""
    combined = " | ".join(row_cells + [link_text])
    if GUJARAT_EXCLUDED_ROW_REGEX.search(combined):
        return False
    for c in row_cells:
        c_clean = c.strip().upper()
        if c_clean in (
            "II", "PART-II", "PART II", "II EXTRA", "PART-II EXTRA", "PART II EXTRA",
        ):
            return False
    return True


def is_general_legislative_entry(text: str) -> bool:
    """Return False if the title/subject matches known personal/non-statutory noise."""
    if not text:
        return True
    return not bool(GENERAL_NOISE_REGEX.search(text))


@dataclass
class PortalProfile:
    key: str
    name: str
    portal_url: str
    archetype: str
    engine: str
    date_format_expected: str
    requires_captcha: bool
    requires_legacy_tls: bool
    notes: str


PORTAL_REGISTRY: Dict[str, PortalProfile] = {
    "1": PortalProfile(
        key="gujarat",
        name="Gujarat",
        portal_url="https://egazette.gujarat.gov.in/GazettesSearch.aspx",
        archetype="ASP.NET WebForms (All Presses + Part-II Exclusion)",
        engine="requests + BeautifulSoup (All Presses; drops only Part-II / Name Changes)",
        date_format_expected="DD/MM/YYYY (all presses)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Searches every Government Press (Gandhinagar, Rajkot, Vadodara, etc.) and keeps all state/departmental parts; default mode drops only Part-II / Part-II Extra name-change and private notices.",
    ),
    "2": PortalProfile(
        key="punjab",
        name="Punjab",
        portal_url="https://dsa.punjab.gov.in/EGazette/finalreport",
        archetype="REST JSON API (FinalFilter + Base64 Output_Copy + Statutory Filter)",
        engine="requests + 16-Worker ThreadPoolExecutor",
        date_format_expected="YYYY-MM-DD",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Downloads Acts, Bills, Ordinances, Rules, Policies, Guidelines, Amendments, and GOs.",
    ),
    "3": PortalProfile(
        key="hp",
        name="Himachal Pradesh",
        portal_url="https://rajpatra.hp.gov.in/searchG.aspx",
        archetype="Gazette-Number Dropdown + OPENFILE1.aspx Issue Download (no CAPTCHA)",
        engine="requests + BeautifulSoup (DDlistGazette keys -> OPENFILE1.aspx?etype=SPECIAL)",
        date_format_expected="<no>/GAZETTE/<YYYY>-<DD/MM/YYYY> dropdown keys",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Downloads full compiled daily Rajpatra issues; private notices inside an issue cannot be split out, so both modes fetch the same issues.",
    ),
    "4": PortalProfile(
        key="kerala",
        name="Kerala",
        portal_url="https://compose.kerala.gov.in/",
        archetype="Archive.org 'keralacompose' Extraordinary/Statutory API + Browser Stream",
        engine="Archive.org JSON API (Extraordinary & Part I/II filter) + Selenium Fallback",
        date_format_expected="YYYY-MM-DD",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Downloads Extraordinary Gazettes (Acts, Ordinances, Bills, S.R.O.s, GOs) and skips Part III/IV Legal Heirship & Name Change notices.",
    ),
    "5": PortalProfile(
        key="uttarakhand",
        name="Uttarakhand",
        portal_url="https://gazettes.uk.gov.in/en/Search/index",
        archetype="JSON Search API (/en/Search/SearchGazette, EntryType 1=Daily, 2=Weekly)",
        engine="requests + LegacyTLSAdapter (0x4), no browser",
        date_format_expected="YYYY-MM-DD in API; DD-MM-YYYY in results (GoDate2 / WeekDate2)",
        requires_captcha=False,
        requires_legacy_tls=True,
        notes="Keeps items by gazette issue date (WeekDate2); default mode drops only the Name-Change category.",
    ),
    "6": PortalProfile(
        key="jk",
        name="Jammu & Kashmir",
        portal_url="https://rgp.jk.gov.in/gazette.html",
        archetype="Static Financial-Year (April-March) HTML Archives",
        engine="requests + BeautifulSoup + Financial-Year Resolver",
        date_format_expected="Financial Year URL (gazette%20<FY>.html) + Link Text Date Parser",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Resolves April-March financial year pages and URL-encodes spaces in PDF paths.",
    ),
    "7": PortalProfile(
        key="lakshadweep",
        name="Lakshadweep",
        portal_url="https://lakshadweep.gov.in/document-category/gazatte-notifications/",
        archetype="S3WaaS WordPress Table (/page/N/) + Affidavit Exclusion Filter",
        engine="requests + BeautifulSoup + Column-2 Date & Title Filter",
        date_format_expected="DD/MM/YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Skips rows titled 'Affidavit from individual' / 'name change' and stops early once row dates are older than start_date.",
    ),
    "8": PortalProfile(
        key="chandigarh",
        name="Chandigarh",
        portal_url="https://egazette.chd.gov.in/",
        archetype="Gazette-Number Dropdown + OPENFILE1.aspx Issue Download (no CAPTCHA)",
        engine="requests + BeautifulSoup (raw DDlistGazette values -> OPENFILE1.aspx?etype=SPECIAL)",
        date_format_expected="<no>/GAZETTE/<YYYY>-<DD/MM/YYYY> (handles spaced and M/D-swapped typos)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Search tabs are CAPTCHA-locked; downloads full compiled issues straight from the homepage dropdown.",
    ),
    "9": PortalProfile(
        key="up",
        name="Uttar Pradesh",
        portal_url="https://dpsup.up.gov.in/en/gazette?Gazettelistslug=en-ordinary-gazette&cd=MgA5AA%3D%3D",
        archetype="ASP.NET WebForms (Government Category Postback + GridView Pager)",
        engine="requests + BeautifulSoup (Ordinary & Extraordinary Portals)",
        date_format_expected="DD/MM/YYYY (txtFromDate / txtToDate + ddlYear)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Queries Government category notifications across Ordinary and Extraordinary UP Gazette endpoints.",
    ),
    "10": PortalProfile(
        key="sikkim",
        name="Sikkim",
        portal_url="https://www.sikkim.gov.in/mygovernment/gazettes",
        archetype="HTML Gazette Table + ?PageNo=N Pagination (Date column only)",
        engine="requests + BeautifulSoup (Multi-Column Date & Classification Parser)",
        date_format_expected="DD Mon YYYY (e.g. '17 Jun 2026')",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Fixes column-index bug in original scraper.py, downloads actual PDFs, and filters for Acts, Ordinances, Rules, Orders, and Policy Decisions.",
    ),
    "11": PortalProfile(
        key="maharashtra",
        name="Maharashtra",
        portal_url="https://egazzete.mahaonline.gov.in/Forms/GazetteSearch.aspx",
        archetype="ASP.NET WebForms Day-by-Day Search + LinkButton PDF Postback",
        engine="requests + BeautifulSoup (no browser)",
        date_format_expected="DD/MM/YYYY (one-day searches; range searches are unreliable)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops only Part two (Change In Name) and Part two (Sankirn); keeps Maharashtra Shasan Rajpatra Part-II.",
    ),
    "12": PortalProfile(
        key="assam",
        name="Assam",
        portal_url="https://dpns.assam.gov.in/document/extraordinary-2026",
        archetype="Drupal / S3WaaS Paginated Document Detail Pages (?page=N)",
        engine="requests + BeautifulSoup (Unified Extraordinary + Weekly Scraper)",
        date_format_expected="DD-MM-YY in PDF filename (dated_20-09-25.pdf) or DD-MM-YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Replaces slow Selenium loop in Assam2025Weekly.py with fast requests across both Extraordinary and Weekly gazettes for all years in range.",
    ),
    "13": PortalProfile(
        key="dnhdd",
        name="DNH & DD",
        portal_url="https://ddd.gov.in/document-category/official-gazette/",
        archetype="S3WaaS document category, /page/N/ pagination",
        engine="requests + BeautifulSoup",
        date_format_expected="DD/MM/YYYY (Date column)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Extraordinary, Series I, II and III. Series III (notary deeds of succession) is kept: one compiled PDF per issue.",
    ),
    "14": PortalProfile(
        key="ladakh",
        name="Ladakh",
        portal_url="https://egazette.ladakh.gov.in/",
        archetype="NIC eGazette (ASP.NET, session in URL): Search by Publish Date + GridView pager",
        engine="requests + BeautifulSoup; PDFs fetched directly from /WriteReadData/<year>/<serial>.pdf",
        date_format_expected="dd-MMM-yyyy (e.g. 16-Nov-2025)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Extraordinary gazettes only (no weekly issues are published). Private-notice filter on subject.",
    ),
    "15": PortalProfile(
        key="goa",
        name="Goa",
        portal_url="https://goaprintingpress.gov.in/search-e-gazettes-by-date/",
        archetype="WordPress search by date (GET), 35-row cap per query",
        engine="requests + BeautifulSoup; weekly windows, split to single days at the cap",
        date_format_expected="DD-MM-YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Series I, II and III; Series III mixes private notices with government notices in one PDF, so it is kept.",
    ),
    "16": PortalProfile(
        key="puducherry",
        name="Puducherry",
        portal_url="https://styandptg.py.gov.in/gazetteyear.html",
        archetype="Static monthly index pages (Ordinary, Extraordinary I and II, Supplementary)",
        engine="requests + BeautifulSoup",
        date_format_expected="DD.MM.YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops the Ordinary gazette's Announcement section (name-change affidavits); unfiltered takes the full issue.",
    ),
    "17": PortalProfile(
        key="madhyapradesh",
        name="Madhya Pradesh",
        portal_url="https://govtpress.mp.gov.in/gazette",
        archetype="CodeIgniter page with an AJAX table (POST, offset paging, 15 rows a page)",
        engine="requests + BeautifulSoup; bisection on the page dates to reach the requested range",
        date_format_expected="DD-MM-YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Ordinary Part 1 to 4 and Extraordinary. Default mode drops only Part 3 (the private part).",
    ),
    "18": PortalProfile(
        key="tamilnadu",
        name="Tamil Nadu",
        portal_url="https://www.stationeryprinting.tn.gov.in/archives.php",
        archetype="PHP list and detail pages with base64 query values",
        engine="requests + BeautifulSoup; weekly issue pages plus one Extraordinary table a year",
        date_format_expected="DD-MM-YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops only Part VI Section 4 of the weekly issue (change of name, private advertisements); all Extraordinary files kept.",
    ),
    "19": PortalProfile(
        key="meghalaya",
        name="Meghalaya",
        portal_url="https://megpns.gov.in/gazette/gazette.html",
        archetype="Static year pages with one link per PDF",
        engine="requests + BeautifulSoup; date and part read from the file name",
        date_format_expected="DD-MM-YY in the file name",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Parts X (Extraordinary), I, IIA, IIB, III, IX. All parts kept; Part IX mixes private affidavits with government notices.",
    ),
    "20": PortalProfile(
        key="nagaland",
        name="Nagaland",
        portal_url="https://govtpress.nagaland.gov.in/",
        archetype="WordPress REST API (posts with one PDF each, plus yearly archive posts)",
        engine="requests + BeautifulSoup; dates from post titles, else from the PDF file names",
        date_format_expected="Free text in titles and file names",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="One combined PDF per fortnightly issue, so default mode and --include-all take the same files.",
    ),
    "21": PortalProfile(
        key="andhrapradesh",
        name="Andhra Pradesh",
        portal_url="https://apegazette.cgg.gov.in/searchAllGazette",
        archetype="Spring form with CSRF; search requires a department (188 searches per window)",
        engine="requests + BeautifulSoup, 4 parallel department searches; PDFs via signed download links",
        date_format_expected="DDMMYYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops the CHANGE OF NAMES issues (Commissioner of Printing, Extraordinary Part II).",
    ),
    "22": PortalProfile(
        key="bihar",
        name="Bihar",
        portal_url="https://egazette.bihar.gov.in/GazettePrinting/SearchGazette.aspx",
        archetype="NIC ASP.NET search by date; PDF returned by a postback (no file URL)",
        engine="requests + BeautifulSoup; pager Page$N postbacks",
        date_format_expected="MM/DD/YYYY",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Weekly Ordinary gazette is one combined PDF that mixes name changes with government notices, so it is kept.",
    ),
    "23": PortalProfile(
        key="karnataka",
        name="Karnataka",
        portal_url="https://erajyapatra.karnataka.gov.in/",
        archetype="ASP.NET, session in URL: part-wise monthly search, file serial read from each row's postback",
        engine="requests + BeautifulSoup; PDFs from /WriteReadData/<year>/<serial>.pdf",
        date_format_expected="dd-MMM-yyyy",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Extraordinary, Weekly and Daily, Parts I to VI. Default mode skips Part IV (private notices).",
    ),
    "24": PortalProfile(
        key="haryana",
        name="Haryana",
        portal_url="https://www.egazetteharyana.gov.in/home.aspx",
        archetype="Portal TLS certificate invalid for its host; Internet Archive (one item per notification)",
        engine="Internet Archive first; numbering-gap check in place of a portal count",
        date_format_expected="YYYY-MM-DD (Internet Archive)",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops notifications whose subject is a change of name (the Ordinary Category 5 items).",
    ),
    "25": PortalProfile(
        key="telangana",
        name="Telangana",
        portal_url="https://tggazette.cgg.gov.in/homeAllGazetteSearch?type=1",
        archetype="One static table per gazette type (whole archive, ~12 MB), filtered locally by date",
        engine="requests + BeautifulSoup; PDFs from viewDocument/<id>",
        date_format_expected="dd-Mon-yyyy",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops Part II 'Change of Name' issues (Commissioner of Printing).",
    ),
    "26": PortalProfile(
        key="manipur",
        name="Manipur",
        portal_url="https://egazettemanipur.mn.gov.in/searchG.aspx",
        archetype="ASP.NET; gazette-number dropdown lists every gazette (search itself has a CAPTCHA, not used)",
        engine="requests + BeautifulSoup; PDFs from OPENFILE1.aspx?ID=<gazette id>",
        date_format_expected="dd/mm/yyyy",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Portal starts 01-08-2025; earlier dates come from Internet Archive. Weekly gazette is one combined PDF.",
    ),
    "27": PortalProfile(
        key="mizoram",
        name="Mizoram",
        portal_url="https://egazette.mizoram.gov.in/",
        archetype="JSON API (Laravel pagination) behind a single-page app",
        engine="requests; month-by-month API pages",
        date_format_expected="YYYY-MM-DD",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Default mode drops the category 'Deed Of Change of Name'.",
    ),
    "28": PortalProfile(
        key="delhi",
        name="Delhi",
        portal_url="https://egazette.gov.in/DelhiGazette.aspx",
        archetype="Central eGazette (NIC ASP.NET), Delhi category search with GridView pager",
        engine="requests + BeautifulSoup; PDFs from /WriteReadData/<year>/<serial>.pdf",
        date_format_expected="dd-MMM-yyyy",
        requires_captcha=False,
        requires_legacy_tls=False,
        notes="Extraordinary (mostly Part IV) and a monthly combined weekly issue; no separate private part.",
    ),
    "29": PortalProfile(
        key="odisha", name="Odisha", portal_url="https://egazette.odisha.gov.in/extraordinary_archival",
        archetype="CodeIgniter archival searches (Extraordinary, Weekly) with CSRF, 10 rows a page",
        engine="requests + BeautifulSoup; PDFs from download_gazette/<id>",
        date_format_expected="dd-mm-yyyy", requires_captcha=False, requires_legacy_tls=False,
        notes="Private notices (name, gender, partnership) are separate sections and are not read in either mode.",
    ),
    "30": PortalProfile(
        key="jharkhand", name="Jharkhand", portal_url="https://egazette.jharkhand.gov.in/SearchGazette.aspx",
        archetype="NIC ASP.NET search by date (same software as Bihar); PDF returned by a postback",
        engine="requests + BeautifulSoup; pager Page$N postbacks",
        date_format_expected="dd/MM/yyyy", requires_captcha=False, requires_legacy_tls=False,
        notes="Weekly Ordinary gazette is one combined PDF; it is kept.",
    ),
    "31": PortalProfile(
        key="chhattisgarh", name="Chhattisgarh", portal_url="https://egazette.cg.nic.in/",
        archetype="Portal did not load (03-12-2026); Internet Archive, weekly issues stored per Part",
        engine="Internet Archive first; numbering-gap check in place of a portal count",
        date_format_expected="YYYY-MM-DD (Internet Archive)", requires_captcha=False, requires_legacy_tls=False,
        notes="Default mode drops weekly Part 3(1) (advertisements and name changes); Part 3(2) statistics kept.",
    ),
    "32": PortalProfile(
        key="andaman", name="Andaman & Nicobar", portal_url="http://andssw1.and.nic.in/doip/index.php/home/srchgazette",
        archetype="CodeIgniter JSON search with rotating CSRF token (HTTP only)",
        engine="requests; PDFs from uploads/gazette/s/<id>.pdf",
        date_format_expected="dd-mm-yyyy", requires_captcha=False, requires_legacy_tls=False,
        notes="Portal holds 2018 and March 2026 onwards only; nothing for 2019-2025 exists online.",
    ),
    "33": PortalProfile(
        key="arunachal", name="Arunachal Pradesh", portal_url="https://printing.arunachal.gov.in/",
        archetype="Portal TLS certificate expired; Internet Archive",
        engine="Internet Archive first; numbering-gap check",
        date_format_expected="YYYY-MM-DD (Internet Archive)", requires_captcha=False, requires_legacy_tls=False,
        notes="Internet Archive's Arunachal items end on 10-12-2025.",
    ),
    "34": PortalProfile(
        key="rajasthan", name="Rajasthan", portal_url="https://reams.rajasthan.gov.in/PrintingStationary/GuestSearch?Searchcategory=Extra%20Ordinary",
        archetype="ASP.NET MVC search, one date per query; documents only in a viewer (no PDF)",
        engine="Portal lists, Internet Archive supplies the files (same document ids)",
        date_format_expected="dd-mm-yyyy", requires_captcha=False, requires_legacy_tls=False,
        notes="Default mode drops the 'Citizen / Government Employee Name Change' records.",
    ),
    "35": PortalProfile(
        key="tripura", name="Tripura", portal_url="https://egazette.tripura.gov.in/egazette/",
        archetype="Search behind a CAPTCHA (not bypassed); Internet Archive",
        engine="Internet Archive first; numbering-gap check",
        date_format_expected="YYYY-MM-DD (Internet Archive)", requires_captcha=False, requires_legacy_tls=False,
        notes="Default mode drops the category 'Affidavit' (private notices filed through the District Judge).",
    ),
    "36": PortalProfile(
        key="central", name="Gazette of India", portal_url="https://egazette.gov.in/SearchMenu.aspx",
        archetype="Central eGazette (NIC ASP.NET): Search menu -> category search (Extraordinary / Weekly), one day a query",
        engine="requests + BeautifulSoup; PDFs from /WriteReadData/<year>/<serial>.pdf; Internet Archive fallback",
        date_format_expected="dd-MMM-yyyy", requires_captcha=False, requires_legacy_tls=False,
        notes="The central gazette. Default mode drops Part IV (private notices: change of name, religion, gender).",
    ),
}


# ============================================================================
# Shared Networking, TLS, Date & File Helpers
# ============================================================================

class LegacyTLSAdapter(HTTPAdapter):
    """
    Enables OpenSSL SSL_OP_LEGACY_SERVER_CONNECT (0x4) for government servers
    (such as gazettes.uk.gov.in) that use legacy unsafe TLS renegotiation.
    """

    def init_poolmanager(self, *args, **kwargs):
        ctx = ssl.create_default_context()
        ctx.options |= 0x4  # SSL_OP_LEGACY_SERVER_CONNECT
        kwargs["ssl_context"] = ctx
        super().init_poolmanager(*args, **kwargs)


def build_http_session(referer: str = "", legacy_tls: bool = False) -> requests.Session:
    s = requests.Session()
    if legacy_tls:
        s.mount("https://", LegacyTLSAdapter())
    else:
        retry = Retry(
            total=3,
            connect=3,
            read=3,
            backoff_factor=0.5,
            status_forcelist=[429, 500, 502, 503, 504],
            allowed_methods=["GET"],
            raise_on_status=False,
        )
        adapter = HTTPAdapter(max_retries=retry)
        s.mount("http://", adapter)
        s.mount("https://", adapter)
    headers = {"User-Agent": USER_AGENT}
    if referer:
        headers["Referer"] = referer
    s.headers.update(headers)
    return s


def safe_filename(text: str, fallback: str = "gazette", max_len: int = 180) -> str:
    cleaned = re.sub(r'[\\/*?:"<>|]', "_", str(text).strip().strip(". "))
    cleaned = re.sub(r"\s+", "_", cleaned)
    if cleaned.lower().endswith(".pdf"):
        cleaned = cleaned[:-4]
    cleaned = cleaned[:max_len] or fallback
    return f"{cleaned}.pdf"


def sanitize_pdf_url(url: str) -> str:
    """URL-encode raw spaces and unsafe characters in the path component of a URL."""
    parsed = urlparse(url.strip())
    encoded_path = quote(parsed.path, safe="/%:@")
    return urlunparse(
        (parsed.scheme, parsed.netloc, encoded_path, parsed.params, parsed.query, parsed.fragment)
    )


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_user_date(date_str: str) -> dt.date:
    """
    Accept YYYY-MM-DD, DD-MM-YYYY, DD/MM/YYYY, YYYY/MM/DD, or DD-Month-YYYY
    and return a datetime.date.
    """
    s = date_str.strip()
    for fmt in ("%Y-%m-%d", "%d-%m-%Y", "%d/%m/%Y", "%Y/%m/%d", "%d-%b-%Y", "%d-%B-%Y", "%d %b %Y", "%d %B %Y"):
        try:
            return dt.datetime.strptime(s, fmt).date()
        except ValueError:
            continue
    extracted = extract_date_from_text(s)
    if extracted:
        return extracted
    raise ValueError(
        f"Invalid date '{date_str}'. Use DD-MM-YYYY (e.g. 01-01-2026) or YYYY-MM-DD (e.g. 2026-01-01)."
    )


def extract_date_from_text(text: str) -> Optional[dt.date]:
    """
    Extract a date from strings across all 12 Indian state gazette formats:
      - DD/MM/YYYY, DD-MM-YYYY, or DD.MM.YYYY (e.g. '24/10/2026', '01-01-2026', '19.07.2025')
      - YYYY-MM-DD or YYYY/MM/DD (e.g. '2026-10-24')
      - DD-Month-YYYY or DD Month YYYY with optional spaces/ordinals
        (e.g. Kerala '20-October -2026', J&K 'dated 02nd April, 2026', Sikkim '17 Jun 2026')
      - Month DD, YYYY (e.g. Chandigarh 'AUG., 01, 2024', 'JANUARY 15, 2026')
      - Assam filename 2-digit year pattern: 'dated_20-09-25.pdf' or 'dated 14-02-25'
    """
    if not text:
        return None
    if "%" in text:
        # URL-encoded names ("dated%2025-11-26") would otherwise glue the "20" of %20 to the day.
        text = unquote(text)

    # 1. DD/MM/YYYY or DD-MM-YYYY (4-digit year)
    m1 = re.search(r"\b(\d{1,2})[/\-.](\d{1,2})[/\-.](19\d{2}|20\d{2})\b", text)
    if m1:
        day, mon, yr = int(m1.group(1)), int(m1.group(2)), int(m1.group(3))
        try:
            return dt.date(yr, mon, day)
        except ValueError:
            pass

    # 2. YYYY-MM-DD (4-digit year)
    m2 = re.search(r"\b(19\d{2}|20\d{2})[/\-.](\d{1,2})[/\-.](\d{1,2})\b", text)
    if m2:
        yr, mon, day = int(m2.group(1)), int(m2.group(2)), int(m2.group(3))
        try:
            return dt.date(yr, mon, day)
        except ValueError:
            pass

    # 3. DD Month YYYY (with optional st/nd/rd/th)
    m3 = re.search(
        r"\b(\d{1,2})(?:st|nd|rd|th)?[\s\-/,.]+([A-Za-z]{3,9})\.?[\s\-/,.]+(19\d{2}|20\d{2})\b",
        text,
        re.IGNORECASE,
    )
    if m3:
        day = int(m3.group(1))
        mon_name = m3.group(2).lower()
        yr = int(m3.group(3))
        mon = MONTH_MAP.get(mon_name) or MONTH_MAP.get(mon_name[:3])
        if mon:
            try:
                return dt.date(yr, mon, day)
            except ValueError:
                pass

    # 4. Month DD, YYYY (e.g. Chandigarh 'DECEMBER 23, 2024' or 'AUG., 01, 2024')
    m4 = re.search(
        r"\b([A-Za-z]{3,9})\.?\s*,?\s*(\d{1,2})\s*,?\s*(19\d{2}|20\d{2})\b",
        text,
        re.IGNORECASE,
    )
    if m4:
        mon_name = m4.group(1).lower()
        day = int(m4.group(2))
        yr = int(m4.group(3))
        mon = MONTH_MAP.get(mon_name) or MONTH_MAP.get(mon_name[:3])
        if mon:
            try:
                return dt.date(yr, mon, day)
            except ValueError:
                pass

    # 5. Assam 'dated_DD-MM-YY' or 'dated-DD-MM-YY' (2-digit year)
    m5 = re.search(
        r"dated[_\-\s.]*(\d{1,2})[/\-_.](\d{1,2})[/\-_.](\d{2})\b",
        text,
        re.IGNORECASE,
    )
    if m5:
        day, mon, yr2 = int(m5.group(1)), int(m5.group(2)), int(m5.group(3))
        yr = 2000 + yr2 if yr2 < 70 else 1900 + yr2
        try:
            return dt.date(yr, mon, day)
        except ValueError:
            pass

    return None


def years_in_range(start_date: dt.date, end_date: dt.date) -> List[str]:
    return [str(y) for y in range(start_date.year, end_date.year + 1)]


def make_chrome_driver(headless: bool = True, download_dir: Optional[Path] = None) -> "webdriver.Chrome":
    if not SELENIUM_AVAILABLE:
        raise RuntimeError("Selenium is not installed. Run: pip install selenium")
    opts = Options()
    if headless:
        opts.add_argument("--headless=new")
    opts.add_argument("--no-sandbox")
    opts.add_argument("--disable-dev-shm-usage")
    opts.add_argument("--window-size=1920,1080")
    opts.add_argument("--disable-blink-features=AutomationControlled")
    opts.add_experimental_option("excludeSwitches", ["enable-automation"])
    opts.add_argument(f"user-agent={USER_AGENT}")
    if download_dir:
        download_dir.mkdir(parents=True, exist_ok=True)
        prefs = {
            "download.default_directory": str(download_dir.resolve()),
            "download.prompt_for_download": False,
            "download.directory_upgrade": True,
            "plugins.always_open_pdf_externally": True,
        }
        opts.add_experimental_option("prefs", prefs)
    return webdriver.Chrome(options=opts)


def append_metadata_csv(csv_path: Path, records: List[Dict[str, str]]) -> None:
    if not records:
        return
    csv_path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "timestamp",
        "state",
        "notification_date",
        "year",
        "category_or_part",
        "filename",
        "status",
        "source_url",
        "saved_path",
    ]
    write_header = not csv_path.exists()
    with open(csv_path, "a", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
        if write_header:
            writer.writeheader()
        for rec in records:
            writer.writerow(rec)


# ============================================================================
# Stage 1 & Stage 2: Live Portal Inspection & Pattern Detection
# ============================================================================

def inspect_portal(profile: PortalProfile, legislative_only: bool = True) -> Dict[str, str]:
    print(f"\n{'=' * 72}")
    print(f"  [STAGE 1] Inspecting Portal: {profile.name} ({profile.portal_url})")
    print(f"{'=' * 72}")

    session = build_http_session(
        referer=profile.portal_url,
        legacy_tls=profile.requires_legacy_tls,
    )
    result = {
        "reachable": "no",
        "status_code": "N/A",
        "detected_features": "",
        "strategy": profile.engine,
    }

    try:
        resp = session.get(profile.portal_url, timeout=20, allow_redirects=True)
        result["status_code"] = str(resp.status_code)
        result["reachable"] = "yes" if resp.status_code < 400 else "no"
        soup = BeautifulSoup(resp.text, "lxml")

        features = []
        if soup.find("input", {"name": "__VIEWSTATE"}):
            features.append("ASP.NET __VIEWSTATE")
        if soup.find(id=re.compile(r"captcha", re.I)):
            features.append("CAPTCHA Input")
        if soup.find("select"):
            features.append(f"{len(soup.find_all('select'))} <select> dropdown(s)")
        if soup.find("table"):
            features.append(f"{len(soup.find_all('table'))} <table> element(s)")
        if "dwr" in resp.text.lower():
            features.append("Java DWR scripts")
        if "datepicker" in resp.text.lower():
            features.append("jQuery Datepicker")
        if "wp-content" in resp.text.lower() or "documents-detail" in resp.text.lower():
            features.append("CMS Paginated Document Table")

        result["detected_features"] = ", ".join(features) if features else "Static HTML / API SPA"
        print(f"  [HTTP] Status: {resp.status_code} | Final URL: {resp.url}")
        print(f"  [DOM ] Detected: {result['detected_features']}")
    except Exception as e:
        print(f"  [WARN] Live probe note ({type(e).__name__}): {e}")
        result["detected_features"] = f"Probe warning: {type(e).__name__}"

    print(f"\n  [STAGE 2] Selected Scraper Strategy for {profile.name}:")
    print(f"    • Archetype        : {profile.archetype}")
    print(f"    • Engine           : {profile.engine}")
    print(f"    • Date Format      : {profile.date_format_expected}")
    print(f"    • Content Filter   : {'EXCLUDE NAME CHANGES ONLY (Keep ALL Govt, Departmental & Legislative Notifications)' if legislative_only else 'ALL GAZETTES (Unfiltered)'}")
    print(f"    • Notes            : {profile.notes}")
    return result


# ============================================================================
# Adapter 1: Gujarat (egazette.gujarat.gov.in/GazettesSearch.aspx)
# ============================================================================

def scrape_gujarat(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
) -> List[Dict[str, str]]:
    base_url = "https://egazette.gujarat.gov.in/GazettesSearch.aspx"
    base_domain = "https://egazette.gujarat.gov.in"
    results_table_id = "ContentPlaceHolder1_gvDocumentList"
    error_label_id = "ContentPlaceHolder1_lblError"
    date_from_field = "ctl00$ContentPlaceHolder1$txtFromDate"
    date_to_field = "ctl00$ContentPlaceHolder1$txtToDate"

    session = build_http_session(referer=base_url)
    target_years = years_in_range(start_date, end_date)
    seen_hashes: Set[str] = set()
    metadata_rows: List[Dict[str, str]] = []
    # Part-II issues already read and confirmed private are remembered so re-runs skip them.
    private_cache_path = out_root / "Gujarat" / ".partII_private_checked.txt"
    private_cache_path.parent.mkdir(parents=True, exist_ok=True)
    private_cache: Set[str] = set()
    if private_cache_path.exists():
        private_cache = {ln.strip() for ln in private_cache_path.read_text(encoding="utf-8").splitlines() if ln.strip()}
    private_dropped = 0
    if legislative_only and not PDF_TEXT_AVAILABLE:
        print("  [Gujarat] pdfminer.six / pypdf not installed: generic Part-II issues cannot be read, so ALL are kept.")

    def req_retry(method: str, url: str, timeout: int = 30, retries: int = 5, **kwargs):
        last_err = None
        for attempt in range(1, retries + 1):
            try:
                r = session.request(method, url, timeout=timeout, **kwargs)
                r.raise_for_status()
                return r
            except requests.RequestException as e:
                last_err = e
                if attempt == retries:
                    break
                time.sleep(min(2 ** (attempt - 1), 15))
        raise last_err  # type: ignore[misc]

    def get_full_form_defaults(soup: BeautifulSoup) -> Dict[str, str]:
        fields = {
            tag["name"]: tag.get("value", "")
            for tag in soup.find_all("input", type="hidden")
            if tag.get("name")
        }
        for sel in soup.find_all("select"):
            name = sel.get("name")
            if name and name not in fields:
                opt = sel.find("option", selected=True) or sel.find("option")
                fields[name] = opt.get("value", "") if opt else ""
        return fields

    def find_dropdown_by_keywords(soup: BeautifulSoup, option_keywords: Tuple[str, ...]) -> Tuple[Optional[str], Optional[str]]:
        for sel in soup.find_all("select"):
            sel_name = sel.get("name", "")
            for opt in sel.find_all("option"):
                txt = opt.get_text(" ", strip=True)
                if any(kw.lower() in txt.lower() for kw in option_keywords):
                    return sel_name, opt.get("value", "")
        return None, None

    def extract_entries(soup: BeautifulSoup) -> Tuple[List[Dict], int]:
        entries = []
        skipped_noise = 0
        seen_u = set()
        table = soup.find("table", {"id": results_table_id})
        if not table:
            return entries, 0

        for tr in table.find_all("tr"):
            tds = tr.find_all("td")
            if not tds:
                continue

            row_cells = [td.get_text(" ", strip=True) for td in tds]
            a = tr.find("a", href=True)
            if not a:
                continue

            href = a["href"].strip()
            parsed_href = urlparse(href)
            path_low = parsed_href.path.lower()
            if not (("viewpdf" in path_low and path_low.endswith(".aspx")) or path_low.endswith(".pdf")):
                continue

            link_text = a.get_text(" ", strip=True)
            # Columns: Sr no | Issue No | Type | Part | Date | Department | Press | Download | Preview
            part_cell = tds[3].get_text(" ", strip=True) if len(tds) >= 4 else ""
            dept_cell = tds[5].get_text(" ", strip=True) if len(tds) >= 6 else ""
            needs_check = False
            if legislative_only:
                status = gujarat_part_two_status(part_cell, dept_cell)
                if status == "check":
                    needs_check = True
                elif status == "keep" and not GUJARAT_PART_TWO_REGEX.search(part_cell) and not is_general_legislative_entry(" ".join(row_cells)):
                    skipped_noise += 1
                    continue

            full_url = href if href.startswith("http") else urljoin(base_domain, href)
            if full_url in seen_u:
                continue
            seen_u.add(full_url)

            issue_text = tds[4].get_text(" ", strip=True) if len(tds) >= 5 else " ".join(row_cells)
            row_date = extract_date_from_text(issue_text) or extract_date_from_text(" ".join(row_cells))
            m_yr = re.search(r"\b(19\d{2}|20\d{2})\b", issue_text or "")
            issue_year = int(m_yr.group(1)) if m_yr else (row_date.year if row_date else None)

            part_label = ""
            dept_label = ""
            for cell in row_cells:
                if not part_label and GUJARAT_ALLOWED_PARTS_REGEX.search(cell):
                    part_label = cell[:25]
                elif len(cell) > 4 and not re.match(r"^[\d/\-]+$", cell) and "gandhinagar" not in cell.lower():
                    if not dept_label:
                        dept_label = cell[:40]

            qs = parse_qs(parsed_href.query)
            doc_id = "_".join(f"{k}-{'_'.join(v)}" for k, v in sorted(qs.items())) if qs else link_text
            date_prefix = row_date.isoformat() if row_date else "undated"
            meta_prefix = "_".join(x for x in (date_prefix, part_cell or part_label, (dept_cell if not GUJARAT_GENERIC_DEPT_REGEX.search(dept_cell) else "")[:40] or dept_label, doc_id) if x)
            fname = safe_filename(meta_prefix)

            entries.append(
                {
                    "url": full_url,
                    "filename": fname,
                    "issue_date": row_date,
                    "issue_year": issue_year,
                    "part": part_cell or part_label or "Statutory",
                    "dept": dept_cell,
                    "needs_check": needs_check,
                }
            )

        return entries, skipped_noise

    def find_next_page(soup: BeautifulSoup, current_page: int) -> Tuple[Optional[str], Optional[str]]:
        pat = re.compile(r"__doPostBack\('([^']+)','([^']+)'\)")
        for a in soup.find_all("a", href=True):
            m = pat.search(a["href"])
            if m and m.group(2) == f"Page${current_page + 1}":
                return m.group(1), m.group(2)
        for a in soup.find_all("a", href=True):
            if a.get_text(strip=True) == str(current_page + 1):
                m = pat.search(a["href"])
                if m:
                    return m.group(1), m.group(2)
        return None, None

    for year in target_years:
        yr_int = int(year)
        yr_start = max(start_date, dt.date(yr_int, 1, 1))
        yr_end = min(end_date, dt.date(yr_int, 12, 31))
        d_from_str = yr_start.strftime("%d/%m/%Y")
        d_to_str = yr_end.strftime("%d/%m/%Y")

        out_dir = out_root / "Gujarat" / year
        out_dir.mkdir(parents=True, exist_ok=True)
        print(f"\n  [Gujarat] Scraping Year {year} ({d_from_str} -> {d_to_str}) -> {out_dir}")

        try:
            resp = req_retry("GET", base_url)
        except Exception as e:
            print(f"  [ERROR] Failed to load Gujarat search page: {e}")
            continue

        landing_soup = BeautifulSoup(resp.text, "lxml")
        year_field, year_val = find_dropdown_by_keywords(landing_soup, (year,))
        press_field, gandhinagar_val = find_dropdown_by_keywords(
            landing_soup, ("Gandhinagar", "Central Press")
        )

        btn_name, btn_val = None, None
        for btn in landing_soup.find_all("input", type="submit"):
            if any(k in btn.get("value", "").lower() for k in ("search", "find", "go")):
                btn_name, btn_val = btn.get("name"), btn.get("value")
                break

        form_data = get_full_form_defaults(landing_soup)
        if year_field and year_val is not None:
            form_data[year_field] = year_val
        form_data[date_from_field] = d_from_str
        form_data[date_to_field] = d_to_str
        if btn_name:
            form_data[btn_name] = btn_val or "Search"

        try:
            resp = req_retry("POST", base_url, data=form_data)
        except Exception as e:
            print(f"  [ERROR] Search POST failed for Gujarat {year}: {e}")
            continue

        soup = BeautifulSoup(resp.text, "lxml")
        err_tag = soup.find(id=error_label_id)
        err_text = err_tag.get_text(" ", strip=True) if err_tag else ""
        fallback_mode = year_val is None

        if err_text:
            fb_data = get_full_form_defaults(landing_soup)
            if btn_name:
                fb_data[btn_name] = btn_val or "Search"
            resp = req_retry("POST", base_url, data=fb_data)
            soup = BeautifulSoup(resp.text, "lxml")
            fallback_mode = True

        page = 1
        while True:
            entries, skipped_noise = extract_entries(soup)
            print(
                f"  [Page {page}] Kept {len(entries)} legislative/statutory issue(s) "
                f"(skipped {skipped_noise} name-change / non-statutory row(s))."
            )
            if not entries and skipped_noise == 0:
                break

            for ent in entries:
                r_date: Optional[dt.date] = ent["issue_date"]
                r_year: Optional[int] = ent["issue_year"]

                if r_date and not (start_date <= r_date <= end_date):
                    continue
                if fallback_mode and r_year and r_year != yr_int:
                    continue

                dest = out_dir / ent["filename"]
                if dest.exists() and dest.stat().st_size > 500:
                    continue
                if ent.get("needs_check") and ent["url"] in private_cache:
                    private_dropped += 1
                    continue

                try:
                    pdf_resp = req_retry("GET", ent["url"], timeout=90, retries=3)
                    data = pdf_resp.content
                except Exception as e:
                    print(f"    [FAIL] {ent['filename']}: {e}")
                    note_failure()
                    continue

                if not data.startswith(b"%PDF-"):
                    note_failure()
                    continue

                if ent.get("needs_check"):
                    if pdf_is_private_notice(data):
                        private_cache.add(ent["url"])
                        with open(private_cache_path, "a", encoding="utf-8") as pcf:
                            pcf.write(ent["url"] + "\n")
                        private_dropped += 1
                        continue
                    ent["part"] = f"{ent.get('part', 'Part-II')} (government notice kept)"
                    print(f"    [KEEP] Part-II issue not confirmed private: {dest.name}")

                h = sha256_bytes(data)
                if h in seen_hashes:
                    continue
                seen_hashes.add(h)

                dest.write_bytes(data)
                print(f"    [OK  ] {dest.name} ({len(data) // 1024} KB)")
                metadata_rows.append(
                    {
                        "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                        "state": "Gujarat",
                        "notification_date": r_date.isoformat() if r_date else "",
                        "year": year,
                        "category_or_part": ent.get("part", ""),
                        "filename": dest.name,
                        "status": "ok",
                        "source_url": ent["url"],
                        "saved_path": str(dest),
                    }
                )
                time.sleep(0.35)

            page_years = [e["issue_year"] for e in entries if e["issue_year"] is not None]
            if fallback_mode and page_years and max(page_years) < yr_int:
                break

            ev_target, ev_arg = find_next_page(soup, page)
            if not ev_target:
                break

            post_data = get_full_form_defaults(soup)
            post_data["__EVENTTARGET"] = ev_target
            post_data["__EVENTARGUMENT"] = ev_arg
            if not fallback_mode and year_field and year_val is not None:
                post_data[year_field] = year_val
                post_data[date_from_field] = d_from_str
                post_data[date_to_field] = d_to_str

            try:
                resp = req_retry("POST", base_url, data=post_data)
                soup = BeautifulSoup(resp.text, "lxml")
                page += 1
                time.sleep(0.5)
            except Exception as e:
                print(f"  [WARN] Pagination stopped at page {page}: {e}")
                break

    if legislative_only:
        print(f"  [Gujarat] Part-II: {private_dropped} issue(s) confirmed private (name change / private notice) and skipped.")
    return metadata_rows


# ============================================================================
# Adapter 2: Punjab (dsa.punjab.gov.in/EGazette/finalreport)
# ============================================================================

def scrape_punjab(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    workers: int = 8,
) -> List[Dict[str, str]]:
    filter_url = "https://dsa.punjab.gov.in/egazette/api/Final/FinalFilter"
    download_url = "https://dsa.punjab.gov.in/egazette/api/Final/Output_Copy"
    headers = {
        "User-Agent": USER_AGENT,
        "Content-Type": "application/json",
        "Accept": "application/json, text/plain, */*",
        "Origin": "https://dsa.punjab.gov.in",
        "Referer": "https://dsa.punjab.gov.in/EGazette/finalreport",
    }

    d_from = start_date.strftime("%Y-%m-%d")
    d_to = end_date.strftime("%Y-%m-%d")
    print(f"\n  [Punjab] Fetching records from API ({d_from} -> {d_to}) ...")

    session = requests.Session()
    session.headers.update(headers)
    r = session.post(filter_url, json={"fromdate": d_from, "todate": d_to}, timeout=90)
    r.raise_for_status()
    records = r.json().get("data", [])
    print(f"  [Punjab] API returned {len(records)} total record(s).")
    if not records:
        return []

    if legislative_only:
        filtered = []
        for rec in records:
            notif_type = str(rec.get("Notification_For", rec.get("Notification_Type", ""))).strip()
            subject = str(rec.get("Subject", rec.get("Gazette_Title", ""))).strip()
            if not is_general_legislative_entry(f"{notif_type} {subject}"):
                continue
            filtered.append(rec)
        print(f"  [Punjab] Kept {len(filtered)} legislative/statutory record(s) after filtering.")
        records = filtered

    seen_hashes: Set[str] = set()
    hash_lock = threading.Lock()
    metadata_rows: List[Dict[str, str]] = []
    meta_lock = threading.Lock()

    def build_punjab_filename(rec: Dict) -> Tuple[str, str, str, str]:
        gaz = re.sub(r'[\\/*?:"<>|\s]+', "_", str(rec.get("Gazette_Number", "")).strip())[:30]
        dept = re.sub(r'[\\/*?:"<>|\s]+', "_", str(rec.get("Dept_Name", "")).strip())[:35]
        ntype = re.sub(r'[\\/*?:"<>|\s]+', "_", str(rec.get("Notification_For", "")).strip())[:20]
        req = str(rec.get("Request_Id", "0")).strip()
        raw_date = str(rec.get("Notification_Date", "")).strip()
        year_str = str(start_date.year)
        date_str = "0000-00-00"
        try:
            parts = raw_date.split(" ")[0].split("/")
            m_val, d_val, y_val = int(parts[0]), int(parts[1]), int(parts[2])
            if m_val > 12:
                m_val, d_val = d_val, m_val
            date_str = f"{y_val:04d}-{m_val:02d}-{d_val:02d}"
            year_str = f"{y_val:04d}"
        except Exception:
            pass
        fname = safe_filename(f"{date_str}_{ntype}_{dept}_{gaz}_req{req}")
        return fname, date_str, year_str, ntype

    def download_one(rec: Dict, final: bool = False) -> bool:
        """Return True when the file is on disk (new or already there)."""
        req_id = str(rec.get("Request_Id", "")).strip()
        if not req_id:
            return True
        fname, date_str, year_str, ntype = build_punjab_filename(rec)
        out_dir = out_root / "Punjab" / year_str
        out_dir.mkdir(parents=True, exist_ok=True)
        out_path = out_dir / fname

        if out_path.exists() and out_path.stat().st_size > 500:
            return True

        s = requests.Session()
        s.headers.update(headers)
        last_err = ""
        for attempt in range(1, 5):
            try:
                resp = s.post(download_url, json={"Request_Id": req_id}, timeout=90)
                raw = resp.content or b""
                pdf_bytes: Optional[bytes] = None
                if resp.status_code == 200 and raw[:5] == b"%PDF-":
                    pdf_bytes = raw
                elif resp.status_code == 200 and raw:
                    try:
                        jdata = resp.json()
                    except ValueError:
                        jdata = {}
                    inner = jdata.get("data", []) if isinstance(jdata, dict) else []
                    if inner and isinstance(inner, list) and inner[0].get("Output_File"):
                        pdf_bytes = base64.b64decode(inner[0]["Output_File"])
                if not pdf_bytes or not pdf_bytes.startswith(b"%PDF-"):
                    # The portal answers a busy moment with an empty body or a non-200,
                    # so these are retried rather than dropped.
                    last_err = f"HTTP {resp.status_code}, {len(raw)} bytes"
                    time.sleep(2 * attempt)
                    continue

                h = sha256_bytes(pdf_bytes)
                with hash_lock:
                    if h in seen_hashes:
                        return True
                    seen_hashes.add(h)

                out_path.write_bytes(pdf_bytes)
                print(f"    [OK  ] {fname} ({len(pdf_bytes) // 1024} KB)")
                with meta_lock:
                    metadata_rows.append(
                        {
                            "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                            "state": "Punjab",
                            "notification_date": date_str,
                            "year": year_str,
                            "category_or_part": ntype,
                            "filename": fname,
                            "status": "ok",
                            "source_url": f"{download_url}?Request_Id={req_id}",
                            "saved_path": str(out_path),
                        }
                    )
                return True
            except Exception as e:
                last_err = str(e)
                time.sleep(2 * attempt)
        if final:
            print(f"    [FAIL] req={req_id}: {last_err}")
            note_failure()
        return False

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(download_one, records))
    missing = [rec for rec, ok in zip(records, results) if not ok]
    if missing:
        print(f"  [Punjab] {len(missing)} file(s) did not come through; trying them again slowly ...")
        time.sleep(10)
        for rec in missing:
            download_one(rec, final=True)
            time.sleep(1)

    return metadata_rows


# ============================================================================
# Adapter 3: Himachal Pradesh (rajpatra.hp.gov.in/searchG.aspx)
# ============================================================================

def scrape_hp(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
) -> List[Dict[str, str]]:
    """
    Himachal Pradesh e-Rajpatra (CAPTCHA-free issue route, verified live 03-12-2026).

    The search forms (searchG / searchN / advSearch) all sit behind a CAPTCHA, and the
    date-only search on searchG.aspx returns no rows. But searchG.aspx itself loads freely
    and its `DDlistGazette` dropdown lists every issue since Aug 2007 as
    `[DD/MM/YYYY] <no>/GAZETTE/<YYYY>-<DD/MM/YYYY>` (numbering restarts each 1 April). Each issue downloads directly from
    `OPENFILE1.aspx?ID=<key>&etype=SPECIAL` (the same link the home page uses).

    Each file is the full compiled daily Rajpatra issue (all departments' notifications
    for that day in one PDF). Private notices printed inside an issue cannot be split out
    at issue level, so both modes download the same issues.
    """
    base = "https://rajpatra.hp.gov.in"
    search_url = f"{base}/searchG.aspx"
    session = build_http_session(referer=base + "/default.aspx")
    # Live option values look like "[25/11/2026] 178/GAZETTE/2026-25/11/2026";
    # the bare key (what OPENFILE1.aspx expects) is the part after the bracketed label.
    re_key = re.compile(r"(\d+)/GAZETTE/(\d{4})\s*-\s*(\d{1,2})/(\d{1,2})/(\d{4})")

    print(f"\n  [HP] Reading the issue list from {search_url} ...")
    try:
        r = session.get(search_url, timeout=45)
        r.raise_for_status()
    except Exception as e:
        print(f"  [ERROR] Could not load HP search page: {e}")
        return []
    soup = BeautifulSoup(r.text, "lxml")
    sel = soup.find("select", {"id": "ContentPlaceHolder1_DDlistGazette"}) or next(
        (s for s in soup.find_all("select") if s.find("option", value=re.compile(r"/GAZETTE/"))), None
    )
    if sel is None:
        print("  [ERROR] HP gazette-number dropdown not found; page layout may have changed.")
        return []

    issues: List[Tuple[str, int, dt.date]] = []
    seen_keys: Set[str] = set()
    for opt in sel.find_all("option"):
        raw = (opt.get("value") or "") + " " + opt.get_text(" ", strip=True)
        m = re_key.search(raw)
        if not m:
            continue
        key = m.group(0).replace(" ", "")
        if key in seen_keys:
            continue
        try:
            d = dt.date(int(m.group(5)), int(m.group(4)), int(m.group(3)))
        except ValueError:
            continue
        if start_date <= d <= end_date:
            seen_keys.add(key)
            issues.append((key, int(m.group(1)), d))
    issues.sort(key=lambda x: (x[2], x[1]))
    print(f"  [HP] {len(issues)} issue(s) dated {start_date} -> {end_date}.")

    metadata_rows: List[Dict[str, str]] = []
    seen_hashes: Set[str] = set()
    for key, num, d in issues:
        out_dir = out_root / "HP" / str(d.year)
        out_dir.mkdir(parents=True, exist_ok=True)
        fname = safe_filename(f"{d.isoformat()}_Rajpatra_No_{num:03d}")
        dest = out_dir / fname
        if dest.exists() and dest.stat().st_size > 1024:
            continue
        url = f"{base}/OPENFILE1.aspx?ID={key}&etype=SPECIAL"
        try:
            pr = session.get(url, timeout=120)
            data = pr.content
        except Exception as e:
            print(f"    [FAIL] {fname}: {e}")
            note_failure()
            continue
        if pr.status_code != 200 or not data.startswith(b"%PDF-") or len(data) < 1024:
            print(f"    [SKIP] {key}: not a PDF (HTTP {pr.status_code}, {len(data)} bytes)")
            note_failure()
            continue
        h = sha256_bytes(data)
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        dest.write_bytes(data)
        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
        metadata_rows.append(
            {
                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                "state": "Himachal Pradesh",
                "notification_date": d.isoformat(),
                "year": str(d.year),
                "category_or_part": f"Daily Rajpatra Issue {num}",
                "filename": fname,
                "status": "ok",
                "source_url": url,
                "saved_path": str(dest),
            }
        )
        time.sleep(0.4)
    return metadata_rows


# ============================================================================
# Adapter 4: Kerala (compose.kerala.gov.in + Archive.org keralacompose API)
# ============================================================================

def kerala_category(ident: str, title: str) -> str:
    text = f"{ident} {title}"
    if "extraordinary" in text.lower():
        return "Extraordinary/Statutory"
    m = re.search(r"\bPart\s*(IV|III|II|I|4|3|2|1)\b", title, re.IGNORECASE)
    if m:
        roman = {"1": "I", "2": "II", "3": "III", "4": "IV"}.get(m.group(1), m.group(1).upper())
        return f"Ordinary Part {roman}"
    return "Ordinary"


def scrape_kerala_via_archive_api(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    seen_hashes: Set[str],
    legislative_only: bool = True,
) -> List[Dict[str, str]]:
    api_url = "https://archive.org/advancedsearch.php"
    d_from = start_date.strftime("%Y-%m-%d")
    d_to = end_date.strftime("%Y-%m-%d")
    query = f"identifier:in.gazette.keralacompose* AND date:[{d_from} TO {d_to}]"

    session = build_http_session(referer="https://archive.org/")
    metadata_rows: List[Dict[str, str]] = []
    page = 1
    rows_per_page = 500

    print(f"\n  [Kerala - Archive API] Querying digitally signed COMPOSE gazettes ({d_from} -> {d_to}) ...")
    kerala_existing: Dict[str, Set[str]] = {}

    while True:
        params = {
            "q": query,
            "fl[]": ["identifier", "title", "date", "description"],
            "sort[]": "date desc",
            "rows": rows_per_page,
            "page": page,
            "output": "json",
        }
        try:
            r = session.get(api_url, params=params, timeout=45)
            r.raise_for_status()
            data = r.json()
        except Exception as e:
            print(f"  [WARN] Archive API query failed on page {page}: {e}")
            break

        docs = data.get("response", {}).get("docs", [])
        num_found = data.get("response", {}).get("numFound", 0)
        if page == 1:
            print(f"  [Kerala - Archive API] Total indexed issues in date range: {num_found}")
        if not docs:
            break

        for doc in docs:
            ident = doc.get("identifier", "")
            title = str(doc.get("title", ""))
            if not ident:
                continue

            if legislative_only:
                is_extraordinary = ("extraordinary" in ident.lower()) or ("extraordinary" in title.lower())
                # Keep Extraordinary + Part I + Part II + Part III (Heads of Departments); skip ONLY Ordinary Part IV (Private Ads / Name Changes)
                if not is_extraordinary and re.search(r"\bPart\s*(?:IV|4)\b", title, re.IGNORECASE):
                    continue
                if not is_general_legislative_entry(title):
                    continue

            raw_date = str(doc.get("date", ""))[:10]
            row_date = extract_date_from_text(raw_date)
            yr_str = str(row_date.year) if row_date else str(start_date.year)

            out_dir = out_root / "Kerala" / yr_str
            out_dir.mkdir(parents=True, exist_ok=True)
            # Every Part III/IV notice in a week shares one title, so the
            # Archive identifier is the only thing that tells them apart.
            id_tail = re.sub(r"^in\.gazette\.keralacompose\.?", "", ident) or ident
            base = f"{raw_date}_{title}" if title else ident
            fname = safe_filename(base, max_len=140)[:-4] + "_" + safe_filename(id_tail, max_len=60)
            dest = out_dir / fname

            if dest.exists() and dest.stat().st_size > 500:
                continue
            if str(out_dir) not in kerala_existing:
                hashes: Set[str] = set()
                for old in out_dir.glob("*.pdf"):
                    try:
                        hashes.add(sha256_bytes(old.read_bytes()))
                    except OSError:
                        pass
                kerala_existing[str(out_dir)] = hashes

            meta_url = f"https://archive.org/metadata/{ident}/files"
            pdf_url = None
            try:
                mr = session.get(meta_url, timeout=30)
                if mr.status_code == 200:
                    for fobj in mr.json().get("result", []):
                        name = fobj.get("name", "")
                        if name.lower().endswith(".pdf"):
                            pdf_url = f"https://archive.org/download/{ident}/{quote(name)}"
                            break
            except Exception:
                pass

            if not pdf_url:
                pdf_url = f"https://archive.org/download/{ident}/{ident}.pdf"

            try:
                pr = session.get(pdf_url, timeout=90, allow_redirects=True)
                if pr.status_code != 200 or not pr.content.startswith(b"%PDF-"):
                    note_failure()
                    continue
                pdf_bytes = pr.content
                h = sha256_bytes(pdf_bytes)
                if h in seen_hashes or h in kerala_existing.get(str(out_dir), set()):
                    continue
                seen_hashes.add(h)
                dest.write_bytes(pdf_bytes)
                kerala_existing.setdefault(str(out_dir), set()).add(h)
                print(f"    [OK  ] {fname} ({len(pdf_bytes) // 1024} KB)")
                metadata_rows.append(
                    {
                        "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                        "state": "Kerala",
                        "notification_date": row_date.isoformat() if row_date else raw_date,
                        "year": yr_str,
                        "category_or_part": kerala_category(ident, title),
                        "filename": fname,
                        "status": "ok",
                        "source_url": pdf_url,
                        "saved_path": str(dest),
                    }
                )
                time.sleep(0.25)
            except Exception as e:
                print(f"    [FAIL] {ident}: {e}")
                note_failure()

        if page * rows_per_page >= num_found:
            break
        page += 1

    return metadata_rows


def scrape_kerala(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    headless: bool = True,
) -> List[Dict[str, str]]:
    seen_hashes: Set[str] = set()
    metadata_rows = scrape_kerala_via_archive_api(
        start_date, end_date, out_root, seen_hashes, legislative_only=legislative_only
    )
    if metadata_rows:
        return metadata_rows

    print("\n  [Kerala] Archive API returned 0 results for this range; attempting live browser stream on compose.kerala.gov.in ...")
    if not SELENIUM_AVAILABLE:
        return metadata_rows

    base_url = "https://compose.kerala.gov.in"
    dl_staging = out_root / "Kerala" / "_browser_downloads"
    driver = make_chrome_driver(headless=headless, download_dir=dl_staging)

    try:
        driver.get(base_url)
        time.sleep(4)
        rows = driver.find_elements(By.XPATH, "//tr[contains(., 'View Gazette') or .//a or .//button]")
        for r_el in rows:
            r_text = r_el.text.strip()
            r_date = extract_date_from_text(r_text)
            if not r_date or not (start_date <= r_date <= end_date):
                continue
            if legislative_only and not is_general_legislative_entry(r_text):
                continue

            btns = r_el.find_elements(By.XPATH, ".//*[contains(normalize-space(.), 'View Gazette') or self::a or self::button]")
            if not btns:
                continue

            before_files = set(dl_staging.glob("*.pdf"))
            driver.execute_script("arguments[0].click();", btns[-1])
            time.sleep(4)
            after_files = set(dl_staging.glob("*.pdf"))
            for nf in list(after_files - before_files):
                yr_str = str(r_date.year)
                out_dir = out_root / "Kerala" / yr_str
                out_dir.mkdir(parents=True, exist_ok=True)
                dest = out_dir / safe_filename(f"kerala_{r_date.isoformat()}_{nf.stem}")
                shutil.move(str(nf), str(dest))
                print(f"    [OK  ] {dest.name}")
                metadata_rows.append(
                    {
                        "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                        "state": "Kerala",
                        "notification_date": r_date.isoformat(),
                        "year": yr_str,
                        "category_or_part": "Latest Gazette",
                        "filename": dest.name,
                        "status": "ok",
                        "source_url": base_url,
                        "saved_path": str(dest),
                    }
                )
    except Exception as e:
        print(f"  [WARN] Live browser stream error: {e}")
    finally:
        driver.quit()

    return metadata_rows


# ============================================================================
# Adapter 5: Uttarakhand (gazettes.uk.gov.in)
# ============================================================================

UTTARAKHAND_BASE = "https://gazettes.uk.gov.in"


def uttarakhand_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Listing only, no PDF downloads (one JSON call per series, a few seconds in total).
    Returns (items, private_skipped, api_failures). Each item: series, issue_date, label, dept, path,
    url, fname, key. The same function drives the download adapter and the Internet Archive verification,
    so both always agree on what the portal holds.
    """
    api = f"{UTTARAKHAND_BASE}/en/Search/SearchGazette"
    if session is None:
        session = build_http_session(referer=f"{UTTARAKHAND_BASE}/en/Search/index", legacy_tls=True)
    session.headers.update({"Content-Type": "application/json; charset=utf-8",
                            "X-Requested-With": "XMLHttpRequest"})

    def to_date(s: object) -> Optional[dt.date]:
        m = re.search(r"(\d{2})-(\d{2})-(\d{4})", str(s or ""))
        if not m:
            return None
        try:
            return dt.date(int(m.group(3)), int(m.group(2)), int(m.group(1)))
        except ValueError:
            return None

    q_from = (start_date - dt.timedelta(days=120)).isoformat()
    q_to = end_date.isoformat()
    result: List[Dict[str, object]] = []
    seen_paths: Set[str] = set()
    skipped_private = api_failures = 0

    for entry_type, series in ((1, "Daily"), (2, "Weekly")):
        payload = {"DepartmentID": "", "SectionID": "", "CategoryID": "", "BhagID": "", "GONo": "",
                   "Subject": "", "fromdate": q_from, "todate": q_to, "WeekDate2": "", "EntryType": entry_type}
        print(f"\n  [Uttarakhand - {series}] Querying search API (GO dates {q_from} -> {q_to}) ...")
        try:
            r = session.post(f"{api}", json=payload, timeout=90)
            r.raise_for_status()
            items = r.json()
        except Exception as e:
            print(f"  [ERROR] Uttarakhand {series} API failed: {e}")
            api_failures += 1
            continue
        if not isinstance(items, list):
            print(f"  [ERROR] Unexpected Uttarakhand {series} response.")
            api_failures += 1
            continue

        kept = 0
        for it in items:
            issue_date = to_date(it.get("WeekDate2")) or to_date(it.get("GoDate2"))
            if not issue_date or not (start_date <= issue_date <= end_date):
                continue
            category = str(it.get("CategoryNameE") or "").strip()
            bhag = str(it.get("BhagNameE") or "").strip()
            subject = str(it.get("SubjectE") or "").strip()
            dept = str(it.get("DepartmentNameE") or "").strip()
            if legislative_only and (
                re.search(r"name[\s\-]*change", category, re.IGNORECASE)
                or not is_general_legislative_entry(f"{category} {subject}")
            ):
                skipped_private += 1
                continue
            path = str(it.get("File_Path_PDF") or "").replace("\\", "/").strip()
            if not path or path in seen_paths:
                continue
            seen_paths.add(path)
            kept += 1
            label = bhag if bhag and bhag.upper() != "NONE" else category
            base_name = os.path.basename(path)
            key_m = UTTARAKHAND_KEY_REGEX.search(base_name)
            result.append(
                {
                    "series": series,
                    "issue_date": issue_date,
                    "label": label,
                    "dept": dept,
                    "path": path,
                    "url": urljoin(UTTARAKHAND_BASE + "/", path.lstrip("/")),
                    "fname": safe_filename(f"{issue_date.isoformat()}_{series}_{label[:20]}_{dept[:35]}_{base_name}"),
                    "key": key_m.group(1) if key_m else os.path.splitext(base_name)[0],
                }
            )
        print(f"  [Uttarakhand - {series}] {kept} item(s) in range kept.")
    return result, skipped_private, api_failures


def scrape_uttarakhand(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    headless: bool = True,
) -> List[Dict[str, str]]:
    """
    Uttarakhand e-Gazette via its JSON search API (verified live 03-12-2026; no browser needed).

    The search page posts JSON to `/en/Search/SearchGazette` with dates in YYYY-MM-DD.
    (The old Selenium adapter typed DD/MM/YYYY, which makes the server return HTTP 500.)
      EntryType 1 = daily / extraordinary notifications
      EntryType 2 = weekly gazette (Bhag 1 ... Bhag 8)
    The API filters on the GO (notification) date, but weekly items are printed weeks later
    (e.g. GO 21-09-2026 -> weekly issue 07-11-2026). So the query reaches 120 days back and
    items are kept by their gazette issue date (WeekDate2, falling back to GoDate2).
    Default mode drops only the 'Name-Change' category and personal-notice subjects.
    """
    session = build_http_session(referer=f"{UTTARAKHAND_BASE}/en/Search/index", legacy_tls=True)
    items, skipped_private, api_failures = uttarakhand_listing(start_date, end_date, legislative_only, session)
    for _ in range(api_failures):
        note_failure()
    print(f"  [Uttarakhand] {len(items)} item(s) to fetch; {skipped_private} private skipped.")

    metadata_rows: List[Dict[str, str]] = []
    seen_hashes: Set[str] = set()
    for it in items:
        issue_date: dt.date = it["issue_date"]  # type: ignore[assignment]
        series, label, dept, url, fname = (str(it[k]) for k in ("series", "label", "dept", "url", "fname"))
        out_dir = out_root / "Uttarakhand" / str(issue_date.year)
        out_dir.mkdir(parents=True, exist_ok=True)
        dest = out_dir / fname
        if dest.exists() and dest.stat().st_size > 1024:
            continue
        try:
            pr = session.get(url, timeout=180)
            data = pr.content
        except Exception as e:
            print(f"    [FAIL] {fname}: {e}")
            note_failure()
            continue
        if pr.status_code != 200 or not data.startswith(b"%PDF-") or len(data) < 1024:
            print(f"    [SKIP] {url}: not a PDF (HTTP {pr.status_code}, {len(data)} bytes)")
            note_failure()
            continue
        h = sha256_bytes(data)
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        dest.write_bytes(data)
        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
        metadata_rows.append(
            {
                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                "state": "Uttarakhand",
                "notification_date": issue_date.isoformat(),
                "year": str(issue_date.year),
                "category_or_part": f"{series} | {label} | {dept}"[:120],
                "filename": fname,
                "status": "ok",
                "source_url": url,
                "saved_path": str(dest),
            }
        )
        time.sleep(0.4)

    return metadata_rows


# ============================================================================
# Adapter 6: Jammu & Kashmir (rgp.jk.gov.in/gazette.html)
# ============================================================================

def scrape_jk(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
) -> List[Dict[str, str]]:
    base = "https://rgp.jk.gov.in"
    session = build_http_session(referer=f"{base}/gazette.html")
    seen_hashes: Set[str] = set()
    metadata_rows: List[Dict[str, str]] = []

    start_fy = start_date.year - 1 if start_date.month < 4 else start_date.year
    end_fy = end_date.year - 1 if end_date.month < 4 else end_date.year
    fy_pages = [str(y) for y in range(start_fy, end_fy + 1)]
    for cy in years_in_range(start_date, end_date):
        if cy not in fy_pages:
            fy_pages.append(cy)

    for fy in fy_pages:
        page_url = f"{base}/gazette%20{fy}.html"
        print(f"\n  [J&K] Checking Archive Page (FY {fy}-{int(fy)+1}): {page_url}")

        try:
            r = session.get(page_url, timeout=30)
            if r.status_code == 404:
                continue
            r.raise_for_status()
            soup = BeautifulSoup(r.text, "lxml")
        except Exception as e:
            print(f"  [WARN] Could not load J&K archive {page_url}: {e}")
            continue

        pdfs: List[Tuple[str, str, Optional[dt.date]]] = []
        seen_u: Set[str] = set()
        for a in soup.find_all("a", href=True):
            href = a["href"].strip().replace("\\", "/")
            if not href or not href.lower().endswith(".pdf"):
                continue
            if href.startswith("http"):
                raw_full_url = href
            elif href.startswith("/"):
                raw_full_url = base + href
            else:
                raw_full_url = page_url.rsplit("/", 1)[0] + "/" + href

            full_url = sanitize_pdf_url(raw_full_url)
            if full_url in seen_u:
                continue
            seen_u.add(full_url)

            link_text = a.get_text(" ", strip=True)
            if legislative_only and not is_general_legislative_entry(link_text):
                continue

            row_date = extract_date_from_text(link_text) or extract_date_from_text(href)
            if row_date and not (start_date <= row_date <= end_date):
                continue

            base_name = os.path.basename(raw_full_url.split("?")[0])
            if row_date and link_text:
                fname = safe_filename(f"{row_date.isoformat()}_{link_text}")
            else:
                fname = safe_filename(link_text or base_name or "jk_gazette")
            pdfs.append((full_url, fname, row_date))

        print(f"  [J&K] Found {len(pdfs)} matching PDF link(s) on gazette%20{fy}.html.")
        for full_url, fname, row_date in pdfs:
            yr_str = str(row_date.year) if row_date else fy
            out_dir = out_root / "J&K" / yr_str
            out_dir.mkdir(parents=True, exist_ok=True)
            dest = out_dir / fname
            if dest.exists() and dest.stat().st_size > 500:
                continue
            try:
                resp = session.get(full_url, timeout=60)
                resp.raise_for_status()
                data = resp.content
                if not data.startswith(b"%PDF-"):
                    note_failure()
                    continue
                h = sha256_bytes(data)
                if h in seen_hashes:
                    continue
                seen_hashes.add(h)
                dest.write_bytes(data)
                print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
                metadata_rows.append(
                    {
                        "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                        "state": "Jammu & Kashmir",
                        "notification_date": row_date.isoformat() if row_date else "",
                        "year": yr_str,
                        "category_or_part": f"FY {fy}-{int(fy)+1}",
                        "filename": fname,
                        "status": "ok",
                        "source_url": full_url,
                        "saved_path": str(dest),
                    }
                )
                time.sleep(0.25)
            except Exception as e:
                print(f"    [FAIL] {fname}: {e}")
                note_failure()

    return metadata_rows


# ============================================================================
# Adapter 7: Lakshadweep (lakshadweep.gov.in/document-category/gazatte-notifications/)
# ============================================================================

def scrape_lakshadweep(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    max_pages: int = 60,
) -> List[Dict[str, str]]:
    base = "https://lakshadweep.gov.in"
    start_url = f"{base}/document-category/gazatte-notifications/"
    session = build_http_session(referer=base)
    seen_urls: Set[str] = set()
    seen_hashes: Set[str] = set()
    candidates: List[Tuple[str, str, Optional[dt.date], str]] = []
    metadata_rows: List[Dict[str, str]] = []

    print(f"\n  [Lakshadweep] Scanning paginated table ({start_date} -> {end_date}) ...")
    for page_num in range(1, max_pages + 1):
        url = start_url if page_num == 1 else f"{start_url}page/{page_num}/"
        try:
            r = session.get(url, timeout=30)
            if r.status_code == 404:
                break
            r.raise_for_status()
            soup = BeautifulSoup(r.text, "lxml")
        except Exception as e:
            print(f"  [WARN] Stopped at page {page_num}: {e}")
            break

        page_dates: List[dt.date] = []
        found_on_page = 0
        skipped_noise = 0

        for tr in soup.find_all("tr"):
            tds = tr.find_all("td")
            if not tds:
                continue
            title_text = tds[0].get_text(" ", strip=True) if len(tds) >= 1 else ""
            date_text = tds[1].get_text(" ", strip=True) if len(tds) >= 2 else ""
            row_date = extract_date_from_text(date_text) or extract_date_from_text(title_text)
            if row_date:
                page_dates.append(row_date)

            if row_date and not (start_date <= row_date <= end_date):
                continue

            if legislative_only and not is_general_legislative_entry(title_text):
                skipped_noise += 1
                continue

            for a in tr.find_all("a", href=True):
                href = a["href"].strip()
                if not href or href.startswith("#") or "javascript" in href.lower():
                    continue
                if not (href.lower().endswith(".pdf") or "wp-content/uploads" in href.lower()):
                    continue
                full_url = href if href.startswith("http") else f"{base}/{href.lstrip('/')}"
                if full_url in seen_urls:
                    continue
                seen_urls.add(full_url)

                url_base = os.path.basename(href.split("?")[0])
                fname = safe_filename(
                    f"{row_date.isoformat() if row_date else f'p{page_num:02d}'}_{title_text[:80]}"
                    if title_text
                    else url_base
                )
                candidates.append((full_url, fname, row_date, title_text))
                found_on_page += 1

        print(
            f"  [Page {page_num:02d}] Matched {found_on_page} statutory PDF(s) in range "
            f"(skipped {skipped_noise} individual affidavit/name-change row(s); total queued: {len(candidates)})"
        )

        if page_dates and max(page_dates) < start_date:
            break
        time.sleep(0.4)

    for full_url, fname, row_date, title_text in candidates:
        yr_str = str(row_date.year) if row_date else str(start_date.year)
        out_dir = out_root / "Lakshadweep" / yr_str
        out_dir.mkdir(parents=True, exist_ok=True)
        dest = out_dir / fname

        if dest.exists() and dest.stat().st_size > 200:
            continue
        try:
            r = session.get(full_url, timeout=90, allow_redirects=True)
            r.raise_for_status()
            data = r.content
            if not data.startswith(b"%PDF-") or len(data) < 1024:
                note_failure()
                continue
            h = sha256_bytes(data)
            if h in seen_hashes:
                continue
            seen_hashes.add(h)
            dest.write_bytes(data)
            print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
            metadata_rows.append(
                {
                    "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                    "state": "Lakshadweep",
                    "notification_date": row_date.isoformat() if row_date else "",
                    "year": yr_str,
                    "category_or_part": title_text[:60],
                    "filename": fname,
                    "status": "ok",
                    "source_url": full_url,
                    "saved_path": str(dest),
                }
            )
            time.sleep(0.3)
        except Exception as e:
            print(f"    [FAIL] {fname}: {e}")
            note_failure()

    return metadata_rows


# ============================================================================
# Adapter 8: Chandigarh (egazette.chd.gov.in)
# Combines `chd_gazette_scraper.py` (OPENFILE.aspx + dropdown) and
# `chandigarh_gazette_scraper.py` (Gazette-No Tab table parser + category filter)
# Enhanced with Direct ASP.NET Postback + Dynamic Max-ID Discovery
# ============================================================================

def scrape_chandigarh(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    headless: bool = True,
) -> List[Dict[str, str]]:
    """
    Chandigarh e-Gazette (CAPTCHA-free issue route, verified live 03-12-2026).

    All four search tabs on egazette.chd.gov.in now carry a CAPTCHA, so the old
    Gazette-No postback / Selenium / OPENFILE ID-scan chain no longer works. But the
    homepage itself loads freely and its `DDlistGazette` dropdown lists every issue as
    `<no>/GAZETTE/<YYYY>-<DD/MM/YYYY>`. Each issue downloads from
    `OPENFILE1.aspx?ID=<raw value>&etype=SPECIAL`.

    The RAW dropdown value must be sent: clerk typos such as
    `72/GAZETTE/2026 - 27/07/2026` (spaces) or `61/GAZETTE/2026-5/19/2026` (M/D swapped)
    only resolve exactly as listed; the cleaned-up key returns an HTML error page.

    Each file is a full compiled issue, so private notices printed inside an issue cannot
    be split out; both modes download the same issues.
    """
    home_url = "https://egazette.chd.gov.in/"
    session = build_http_session(referer=home_url)
    re_val = re.compile(r"^\s*(\d+)\s*/\s*GAZETTE\s*/\s*(\d{4})\s*-\s*(\d{1,2})/(\d{1,2})/(\d{4})\s*$")

    print(f"\n  [Chandigarh] Reading the issue list from {home_url} ...")
    try:
        r = session.get(home_url, timeout=60)
        r.raise_for_status()
    except Exception as e:
        print(f"  [ERROR] Could not load Chandigarh homepage: {e}")
        return []
    soup = BeautifulSoup(r.text, "lxml")
    sel = soup.find("select", {"id": "ContentPlaceHolder1_DDlistGazette"}) or next(
        (s for s in soup.find_all("select") if s.find("option", value=re.compile(r"/GAZETTE/"))), None
    )
    if sel is None:
        print("  [ERROR] Chandigarh gazette-number dropdown not found; page layout may have changed.")
        return []

    issues: List[Tuple[str, int, dt.date]] = []
    seen_norm: Set[str] = set()
    for opt in sel.find_all("option"):
        raw = opt.get("value") or ""
        m = re_val.match(raw)
        if not m:
            continue
        num, yr = int(m.group(1)), int(m.group(2))
        a, b, y = int(m.group(3)), int(m.group(4)), int(m.group(5))
        d: Optional[dt.date] = None
        for day, mon in ((a, b), (b, a)):  # DD/MM first, then the swapped M/D typo
            try:
                cand = dt.date(y, mon, day)
            except ValueError:
                continue
            if cand.year == yr:
                d = cand
                break
        if d is None or not (start_date <= d <= end_date):
            continue
        norm = f"{num}/{d.isoformat()}"
        if norm in seen_norm:
            continue  # the same issue listed several times
        seen_norm.add(norm)
        issues.append((raw, num, d))
    issues.sort(key=lambda x: (x[2], x[1]))
    print(f"  [Chandigarh] {len(issues)} issue(s) dated {start_date} -> {end_date}.")

    metadata_rows: List[Dict[str, str]] = []
    seen_hashes: Set[str] = set()
    for raw, num, d in issues:
        out_dir = out_root / "Chandigarh" / str(d.year)
        out_dir.mkdir(parents=True, exist_ok=True)
        fname = safe_filename(f"{d.isoformat()}_Chandigarh_Gazette_No_{num:03d}")
        dest = out_dir / fname
        if dest.exists() and dest.stat().st_size > 1024:
            continue
        url = f"{home_url}OPENFILE1.aspx?ID={quote(raw, safe='/')}&etype=SPECIAL"
        try:
            pr = session.get(url, timeout=90)
            data = pr.content
        except Exception as e:
            print(f"    [FAIL] {fname}: {e}")
            note_failure()
            continue
        if pr.status_code != 200 or not data.startswith(b"%PDF-") or len(data) < 1024:
            print(f"    [SKIP] {raw}: not a PDF (HTTP {pr.status_code}, {len(data)} bytes)")
            note_failure()
            continue
        h = sha256_bytes(data)
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        dest.write_bytes(data)
        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
        metadata_rows.append(
            {
                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                "state": "Chandigarh",
                "notification_date": d.isoformat(),
                "year": str(d.year),
                "category_or_part": f"Gazette Issue {num}",
                "filename": fname,
                "status": "ok",
                "source_url": url,
                "saved_path": str(dest),
            }
        )
        time.sleep(0.4)
    return metadata_rows


# ============================================================================
# Adapter 9: Uttar Pradesh (dpsup.up.gov.in/en/gazette)
# Incorporates `up_ordinary_scraper.py` + Dynamic Extraordinary Slug Discovery
# ============================================================================

def scrape_up(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
) -> List[Dict[str, str]]:
    """
    Uttar Pradesh e-Gazette Scraper (Ordinary & Extraordinary):
      - Starts from `https://dpsup.up.gov.in/en/gazette?Gazettelistslug=en-ordinary-gazette&cd=MgA5AA%3D%3D`
        and dynamically discovers any additional Gazette navigation links (such as
        Extraordinary Gazette with its exact `cd=` token) from the portal header.
      - Uses ASP.NET WebForms postbacks with `ddlGazetteCategory = "Government"`,
        `txtFromDate = DD/MM/YYYY`, `txtToDate = DD/MM/YYYY`, and paginates through
        `ContentPlaceHolder_Body_gdvGazetteContent`.
    """
    site_root = "https://dpsup.up.gov.in"
    ordinary_url = "https://dpsup.up.gov.in/en/gazette?Gazettelistslug=en-ordinary-gazette&cd=MgA5AA%3D%3D"
    # Verified live 03-12-2026. The old discovery skipped any link containing "ordinary-gazette",
    # which also matched "en-extra-ordinary-gazette", so Extraordinary was never scraped.
    portals: List[Tuple[str, str]] = [
        ("Ordinary", ordinary_url),
        ("Extraordinary", "https://dpsup.up.gov.in/en/gazette?Gazettelistslug=en-extra-ordinary-gazette&cd=MwAwAA%3D%3D"),
    ]

    session = build_http_session(referer=site_root)
    target_years = years_in_range(start_date, end_date)
    seen_hashes: Set[str] = set()
    metadata_rows: List[Dict[str, str]] = []

    # Dynamically discover Extraordinary Gazette URL (with its exact `cd=` token) from nav menu
    try:
        r_init = session.get(ordinary_url, timeout=30)
        if r_init.status_code == 200:
            init_soup = BeautifulSoup(r_init.text, "lxml")
            for a in init_soup.find_all("a", href=True):
                href = a["href"].strip()
                slug = (parse_qs(urlparse(href).query).get("Gazettelistslug") or [""])[0].lower()
                if ("/gazette?" in href.lower() or href.lower().startswith("en/gazette?")) and slug and slug not in (
                    "en-ordinary-gazette", "en-extra-ordinary-gazette"
                ):
                    full_u = urljoin(site_root + "/", href)
                    label = a.get_text(" ", strip=True) or "Extraordinary"
                    if all(slug not in u.lower() for _, u in portals):
                        portals.append((label[:25], full_u))
    except Exception:
        pass

    def hidden_fields(soup: BeautifulSoup) -> Dict[str, str]:
        return {
            inp["name"]: inp.get("value", "")
            for inp in soup.select("input[type='hidden'][name]")
        }

    def base_form_values(gtype_label: str = "Ordinary") -> Dict[str, str]:
        # Only the Ordinary page has the Government/Private category dropdown; the
        # Extraordinary page has a sub-department dropdown instead.
        if gtype_label != "Ordinary":
            return {
                "ctl00$ContentPlaceHolder_Body$txtGazetteContent": "",
                "ctl00$ContentPlaceHolder_Body$txtGazetteNo": "",
                "ctl00$ContentPlaceHolder_Body$txtFromDate": "",
                "ctl00$ContentPlaceHolder_Body$txtToDate": "",
                "ctl00$ContentPlaceHolder_Body$ddlDepartment": "0",
                "ctl00$ContentPlaceHolder_Body$ddlSubDepartment": "0",
                "ctl00$ContentPlaceHolder_Body$ddlPerPageData": "50",
                "ctl00$ContentPlaceHolder_Body$ddlMonth": "0",
                "ctl00$ContentPlaceHolder_Body$ddlYear": "0",
                "ctl00$ContentPlaceHolder_Body$btnSearch": "Search",
            }
        return {
            "ctl00$ContentPlaceHolder_Body$txtGazetteContent": "",
            "ctl00$ContentPlaceHolder_Body$txtGazetteNo": "",
            "ctl00$ContentPlaceHolder_Body$txtFromDate": "",
            "ctl00$ContentPlaceHolder_Body$txtToDate": "",
            "ctl00$ContentPlaceHolder_Body$ddlGazetteCategory": "Government" if legislative_only else "0",
            "ctl00$ContentPlaceHolder_Body$ddlDepartment": "0",
            "ctl00$ContentPlaceHolder_Body$ddlPerPageData": "50",
            "ctl00$ContentPlaceHolder_Body$ddlMonth": "0",
            "ctl00$ContentPlaceHolder_Body$ddlYear": "0",
            "ctl00$ContentPlaceHolder_Body$btnSearch": "Search",
        }

    def parse_up_rows(soup: BeautifulSoup) -> List[Dict[str, str]]:
        table = soup.find("table", id="ContentPlaceHolder_Body_gdvGazetteContent")
        if not table:
            return []
        rows: List[Dict[str, str]] = []
        for tr in table.find_all("tr"):
            tds = tr.find_all("td")
            if len(tds) < 6:
                continue
            link = tr.find("a", href=True)
            href = link["href"].strip() if link else ""
            pdf_url = urljoin(site_root + "/", href) if href else ""
            rows.append(
                {
                    "s_no": tds[0].get_text(" ", strip=True),
                    "department": tds[1].get_text(" ", strip=True),
                    "title": tds[2].get_text(" ", strip=True),
                    "gazette_no": tds[3].get_text(" ", strip=True),
                    "gazette_date": tds[4].get_text(" ", strip=True),
                    "upload_date": tds[5].get_text(" ", strip=True),
                    "pdf_url": pdf_url,
                }
            )
        return rows

    def extract_page_targets(soup: BeautifulSoup) -> List[int]:
        table = soup.find("table", id="ContentPlaceHolder_Body_gdvGazetteContent")
        if not table:
            return []
        targets = []
        for a in table.find_all("a", href=True):
            m = re.search(r"Page\$(\d+)", a["href"])
            if m:
                targets.append(int(m.group(1)))
        return sorted(set(targets))

    for gtype_label, portal_url in portals:
        for year in target_years:
            yr_int = int(year)
            yr_start = max(start_date, dt.date(yr_int, 1, 1))
            yr_end = min(end_date, dt.date(yr_int, 12, 31))
            d_from_str = yr_start.strftime("%d/%m/%Y")
            d_to_str = yr_end.strftime("%d/%m/%Y")

            print(f"\n  [Uttar Pradesh - {gtype_label}] Scraping Year {year} ({d_from_str} -> {d_to_str}) ...")
            try:
                r = session.get(portal_url, timeout=45)
                if r.status_code >= 400:
                    continue
                soup = BeautifulSoup(r.text, "lxml")
            except Exception as e:
                print(f"  [WARN] Could not open UP {gtype_label} portal: {e}")
                continue

            if not soup.find("input", {"name": "__VIEWSTATE"}):
                continue

            payload = hidden_fields(soup)
            payload.update(base_form_values(gtype_label))
            payload["ctl00$ContentPlaceHolder_Body$txtFromDate"] = d_from_str
            payload["ctl00$ContentPlaceHolder_Body$txtToDate"] = d_to_str
            payload["ctl00$ContentPlaceHolder_Body$ddlYear"] = "0"  # "0" = all upload years; the portal filters by upload year, not gazette date
            payload["__EVENTTARGET"] = ""
            payload["__EVENTARGUMENT"] = ""

            try:
                r2 = session.post(portal_url, data=payload, timeout=60)
                r2.raise_for_status()
                soup = BeautifulSoup(r2.text, "lxml")
            except Exception as e:
                print(f"  [WARN] UP search POST failed for {year}: {e}")
                continue

            current_page = 1
            seen_keys: Set[Tuple[str, str, str]] = set()
            while True:
                rows = parse_up_rows(soup)
                print(f"  [UP {gtype_label} Page {current_page}] Parsed {len(rows)} row(s).")
                for row in rows:
                    row_date = extract_date_from_text(row["gazette_date"])
                    if row_date and not (start_date <= row_date <= end_date):
                        continue
                    if legislative_only and not is_general_legislative_entry(f"{row['department']} {row['title']}"):
                        continue
                    pdf_url = row["pdf_url"]
                    if not pdf_url:
                        continue
                    key = (row["gazette_no"], row["gazette_date"], pdf_url)
                    if key in seen_keys:
                        continue
                    seen_keys.add(key)

                    yr_str = str(row_date.year) if row_date else year
                    folder_slug = re.sub(r"[^a-z0-9]+", "_", gtype_label.lower()).strip("_") or "ordinary"
                    out_dir = out_root / "UP" / folder_slug / yr_str
                    out_dir.mkdir(parents=True, exist_ok=True)
                    fname = safe_filename(
                        f"{row_date.isoformat() if row_date else year}_{row['gazette_no']}_{row['department'][:35]}_{row['title'][:45]}"
                    )
                    dest = out_dir / fname
                    if dest.exists() and dest.stat().st_size > 500:
                        continue

                    try:
                        pr = session.get(pdf_url, timeout=90)
                        if pr.status_code != 200 or not pr.content.startswith(b"%PDF-"):
                            note_failure()
                            continue
                        data = pr.content
                        h = sha256_bytes(data)
                        if h in seen_hashes:
                            continue
                        seen_hashes.add(h)
                        dest.write_bytes(data)
                        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
                        metadata_rows.append(
                            {
                                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                                "state": "Uttar Pradesh",
                                "notification_date": row_date.isoformat() if row_date else row["gazette_date"],
                                "year": yr_str,
                                "category_or_part": f"{gtype_label} - {row['department'][:40]}",
                                "filename": fname,
                                "status": "ok",
                                "source_url": pdf_url,
                                "saved_path": str(dest),
                            }
                        )
                        time.sleep(0.15)
                    except Exception as e:
                        print(f"    [FAIL] {fname}: {e}")
                        note_failure()

                pages = extract_page_targets(soup)
                nxt = next((p for p in pages if p > current_page), None)
                if nxt is None:
                    break

                page_payload = hidden_fields(soup)
                page_payload.update(base_form_values(gtype_label))
                page_payload["ctl00$ContentPlaceHolder_Body$txtFromDate"] = d_from_str
                page_payload["ctl00$ContentPlaceHolder_Body$txtToDate"] = d_to_str
                page_payload["ctl00$ContentPlaceHolder_Body$ddlYear"] = "0"  # "0" = all upload years; the portal filters by upload year, not gazette date
                page_payload["__EVENTTARGET"] = "ctl00$ContentPlaceHolder_Body$gdvGazetteContent"
                page_payload["__EVENTARGUMENT"] = f"Page${nxt}"
                page_payload.pop("ctl00$ContentPlaceHolder_Body$btnSearch", None)

                try:
                    pr_next = session.post(portal_url, data=page_payload, timeout=60)
                    pr_next.raise_for_status()
                    soup = BeautifulSoup(pr_next.text, "lxml")
                    current_page = nxt
                    time.sleep(0.2)
                except Exception as e:
                    print(f"  [WARN] UP pagination stopped at page {current_page}: {e}")
                    break

    return metadata_rows


# ============================================================================
# Adapter 10: Sikkim (sikkim.gov.in/mygovernment/gazettes)
# Fixes column-mapping bug in `scraper.py`, adds multi-page pagination,
# filters by Classification, and downloads actual PDFs
# ============================================================================

def scrape_sikkim(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    max_pages: int = 1300,
) -> List[Dict[str, str]]:
    """
    Sikkim e-Gazette (verified live 03-12-2026).

    Table columns: Gazette No. | Title | Classification | Department | Date | Download,
    newest first, 10 rows per page. Pagination is a JS widget that loads
    `/mygovernment/gazettes?PageNo=<N>&sTerm=` (there are no page links in the HTML, so the
    old link-following loop only ever saw page 1). Dates are read ONLY from the Date column:
    the old adapter took the first date anywhere in the row, so titles like
    "Notification ... dated 19th June" produced wrong dates and an early stop.
    Default mode drops only personal / name-change entries.
    """
    base_url = "https://www.sikkim.gov.in"
    list_url = f"{base_url}/mygovernment/gazettes"
    session = build_http_session(referer=list_url)
    # Browser-like headers: the same URL answers a browser with the full table (verified in the built-in browser).
    session.headers.update({
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    })
    seen_urls: Set[str] = set()
    seen_hashes: Set[str] = set()
    candidates: List[Dict[str, object]] = []
    metadata_rows: List[Dict[str, str]] = []

    print(f"\n  [Sikkim] Scanning {list_url} ({start_date} -> {end_date}) ...")
    col = {"no": 0, "title": 1, "class": 2, "dept": 3, "date": 4}
    for page in range(1, max_pages + 1):
        r = None
        last_err: object = ""
        for attempt in range(1, 4):  # the site is unreliable: three tries per page, with a growing pause
            try:
                r = session.get(list_url, params={"PageNo": page, "sTerm": ""}, timeout=60)
                r.raise_for_status()
                if "<tr" in r.text:
                    break
                last_err = f"no table in response ({len(r.text)} chars)"
            except Exception as e:
                last_err = e
            r = None
            time.sleep(2 * attempt)
        if r is None:
            print(f"  [WARN] Stopped at Sikkim page {page} after 3 tries: {last_err}")
            note_failure()
            break
        soup = BeautifulSoup(r.text, "lxml")
        trs = soup.find_all("tr")
        if trs:
            hdr = [c.get_text(" ", strip=True).lower() for c in trs[0].find_all(["th", "td"])]
            for i, h in enumerate(hdr):
                if h.startswith("gazette"):
                    col["no"] = i
                elif h.startswith("title") or h.startswith("subject"):
                    col["title"] = i
                elif h.startswith("classification"):
                    col["class"] = i
                elif h.startswith("department"):
                    col["dept"] = i
                elif h == "date":
                    col["date"] = i
        page_dates: List[dt.date] = []
        matched = 0
        for tr in trs[1:]:
            # The Gazette No. is a <th scope="row">, so cells must include both th and td to line up with the header.
            tds = tr.find_all(["th", "td"])
            if len(tds) <= col["date"]:
                continue
            cell = lambda k: tds[col[k]].get_text(" ", strip=True) if len(tds) > col[k] else ""
            row_date = extract_date_from_text(cell("date"))
            if row_date:
                page_dates.append(row_date)
            if not row_date or not (start_date <= row_date <= end_date):
                continue
            title, classification = cell("title"), cell("class")
            if legislative_only and not is_general_legislative_entry(f"{title} {classification}"):
                continue
            a = next((x for x in tr.find_all("a", href=True)
                      if ".pdf" in x["href"].lower() or "/uploads/gazette/" in x["href"].lower()), None)
            if not a:
                note_failure()
                continue
            full_url = sanitize_pdf_url(urljoin(base_url, a["href"].strip()))
            if full_url in seen_urls:
                continue
            seen_urls.add(full_url)
            candidates.append({"url": full_url, "gaz_no": cell("no"), "classification": classification,
                               "dept": cell("dept"), "subject": title, "date": row_date})
            matched += 1
        if not page_dates:
            if page == 1:
                # Say exactly what came back, so a changed or blocked page is visible in the log.
                body = re.sub(r"\s+", " ", soup.get_text(" ", strip=True))[:300]
                hdr_cells = [c.get_text(" ", strip=True) for c in trs[0].find_all(["th", "td"])] if trs else []
                print(f"  [WARN] Sikkim page 1 gave no dates: HTTP {r.status_code}, {len(r.text)} chars, {len(trs)} <tr>, "
                      f"header {hdr_cells}, final URL {r.url}")
                print(f"  [WARN] Page text starts: {body}")
                note_failure()
            break
        if matched:
            print(f"  [Sikkim Page {page}] {matched} gazette(s) in range.")
        if max(page_dates) < start_date:
            print(f"  [STOP] Sikkim page {page} is entirely older than {start_date} (newest {max(page_dates)}).")
            break
        time.sleep(0.25)

    for item in candidates:
        row_date = item["date"]  # type: ignore[assignment]
        yr_str = str(row_date.year)  # type: ignore[union-attr]
        out_dir = out_root / "Sikkim" / yr_str
        out_dir.mkdir(parents=True, exist_ok=True)
        fname = safe_filename(f"{row_date.isoformat()}_{item['gaz_no']}_{item['classification']}_{str(item['subject'])[:50]}")  # type: ignore[union-attr]
        dest = out_dir / fname
        if dest.exists() and dest.stat().st_size > 1024:
            continue
        try:
            pr = session.get(str(item["url"]), timeout=90)
            data = pr.content
        except Exception as e:
            print(f"    [FAIL] {fname}: {e}")
            note_failure()
            continue
        if pr.status_code != 200 or not data.startswith(b"%PDF-") or len(data) < 1024:
            print(f"    [SKIP] {item['url']}: not a PDF (HTTP {pr.status_code}, {len(data)} bytes)")
            note_failure()
            continue
        h = sha256_bytes(data)
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        dest.write_bytes(data)
        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
        metadata_rows.append(
            {
                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                "state": "Sikkim",
                "notification_date": row_date.isoformat(),  # type: ignore[union-attr]
                "year": yr_str,
                "category_or_part": str(item["classification"])[:60],
                "filename": fname,
                "status": "ok",
                "source_url": str(item["url"]),
                "saved_path": str(dest),
            }
        )
        time.sleep(0.25)
    return metadata_rows


# ============================================================================
# Adapter 11: Maharashtra (egazzete.mahaonline.gov.in/Forms/GazetteSearch.aspx)
# Full Decompiled Logic from `maha_gazette_scraper.cpython-313.pyc` +
# `adaptive_maharashtra_scraper.py` + Part-II Name-Change Filter
# ============================================================================

def scrape_maharashtra(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    headless: bool = True,
) -> List[Dict[str, str]]:
    """
    Maharashtra e-Gazette via plain ASP.NET postbacks (verified live 03-12-2026; no browser).

    The form changed: the Year dropdown is gone, so the old Selenium control discovery failed.
    The page now takes Division, Section, From/To Date (DD/MM/YYYY) and Gazette Type, and
    "-----Select-----" in Division/Section plus an empty Type returns every gazette.
    Multi-day searches are unreliable (02-05 Nov returned nothing while 03 Nov alone returned
    5 rows), but one-day searches are consistent (16-25 Nov day by day = 69 rows, identical to
    the range search), so this adapter searches ONE DAY AT A TIME.
    Each row's "View" LinkButton postback returns the PDF bytes directly.

    Default mode drops only the private sections: "Part two (Change In Name)" and
    "Part two (Sankirn)" (weekly miscellaneous notices and advertisements). It KEEPS
    "Maharashtra Shasan Rajpatra Part-II", which carries SRA, GST and municipal-corporation
    notifications.
    """
    url = "https://egazzete.mahaonline.gov.in/Forms/GazetteSearch.aspx"
    session = build_http_session(referer=url)
    re_target = re.compile(r"__doPostBack\('([^']+)'")

    def hidden(soup: BeautifulSoup) -> Dict[str, str]:
        return {i["name"]: i.get("value", "") for i in soup.select("input[type='hidden'][name]")}

    metadata_rows: List[Dict[str, str]] = []
    seen_rows: Set[Tuple[str, ...]] = set()
    seen_hashes: Set[str] = set()
    skipped_private = 0

    day = start_date
    while day <= end_date:
        dstr = day.strftime("%d/%m/%Y")
        try:
            land = BeautifulSoup(session.get(url, timeout=60).text, "lxml")
            form = hidden(land)
            form.update({
                "ctl00$CPH$ddldivision": "-----Select-----",
                "ctl00$CPH$ddlSection": "-----Select-----",
                "ctl00$CPH$ddlGazetteType": "",
                "ctl00$CPH$txtfromDate": dstr,
                "ctl00$CPH$txtToDate": dstr,
                "ctl00$CPH$btnSearch": "Search",
            })
            res = BeautifulSoup(session.post(url, data=form, timeout=90).text, "lxml")
        except Exception as e:
            print(f"  [WARN] Maharashtra search failed for {dstr}: {e}")
            note_failure()
            day += dt.timedelta(days=1)
            continue

        grid = res.find("table", id="CPH_GridView2")
        rows = grid.find_all("tr")[1:] if grid else []
        print(f"  [Maharashtra {day.isoformat()}] {len(rows)} gazette(s) listed.")
        res_hidden = hidden(res)

        for tr in rows:
            tds = tr.find_all("td")
            if len(tds) < 9:
                continue
            division, section, gtype = (tds[i].get_text(" ", strip=True) for i in (1, 2, 3))
            from_d, to_d = tds[4].get_text(strip=True), tds[5].get_text(strip=True)
            subject = tds[6].get_text(" ", strip=True)
            key = (division, section, gtype, from_d, to_d, subject[:120])
            if key in seen_rows:
                continue
            seen_rows.add(key)
            if legislative_only and (
                MAHARASHTRA_EXCLUDED_SECTION_REGEX.search(section)
                or not is_general_legislative_entry(subject)
            ):
                skipped_private += 1
                continue
            link = tr.find("a", href=re_target)
            m = re_target.search(link["href"]) if link else None
            if not m:
                note_failure()
                continue

            gdate = extract_date_from_text(from_d.replace("/", "-")) or day
            out_dir = out_root / "Maharashtra" / str(gdate.year)
            out_dir.mkdir(parents=True, exist_ok=True)
            sec_slug = re.sub(r"[^A-Za-z0-9]+", "-", section).strip("-")[:30]
            div_slug = re.sub(r"[^A-Za-z0-9]+", "-", division).strip("-")[:20]
            typ = "Extra" if "extra" in gtype.lower() else "Ordinary"
            sr = tds[0].get_text(strip=True)
            fname = safe_filename(f"{gdate.isoformat()}_{typ}_{div_slug}_{sec_slug}_{sr}")
            dest = out_dir / fname
            if dest.exists() and dest.stat().st_size > 1024:
                continue

            pb = dict(res_hidden)
            pb.update({
                "ctl00$CPH$ddldivision": "-----Select-----",
                "ctl00$CPH$ddlSection": "-----Select-----",
                "ctl00$CPH$ddlGazetteType": "",
                "ctl00$CPH$txtfromDate": dstr,
                "ctl00$CPH$txtToDate": dstr,
                "__EVENTTARGET": m.group(1),
                "__EVENTARGUMENT": "",
            })
            try:
                pr = session.post(url, data=pb, timeout=180)
                data = pr.content
            except Exception as e:
                print(f"    [FAIL] {fname}: {e}")
                note_failure()
                continue
            if not data.startswith(b"%PDF-") or len(data) < 1024:
                print(f"    [SKIP] {division} / {section} {from_d}: not a PDF ({len(data)} bytes)")
                note_failure()
                continue
            h = sha256_bytes(data)
            if h in seen_hashes:
                continue
            seen_hashes.add(h)
            dest.write_bytes(data)
            print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
            metadata_rows.append(
                {
                    "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                    "state": "Maharashtra",
                    "notification_date": gdate.isoformat(),
                    "year": str(gdate.year),
                    "category_or_part": f"{gtype} | {division} | {section}"[:120],
                    "filename": fname,
                    "status": "ok",
                    "source_url": url,
                    "saved_path": str(dest),
                }
            )
            time.sleep(0.3)
        day += dt.timedelta(days=1)
        time.sleep(0.3)

    print(f"  [Maharashtra] Skipped {skipped_private} private (Change In Name / Sankirn) gazette(s).")
    return metadata_rows


# ============================================================================
# Adapter 12: Assam (dpns.assam.gov.in/document/extraordinary-<YEAR> & weekly-gazette-<YEAR>)
# Unifies `Assam2025Extra.py` and `Assam2025Weekly.py` using fast `requests` + `BeautifulSoup`
# ============================================================================

def scrape_assam(
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    max_pages_per_series: int = 150,
) -> List[Dict[str, str]]:
    """
    Assam e-Gazette Unified Scraper (Extraordinary + Weekly):
    Combines `Assam2025Extra.py` and `Assam2025Weekly.py` into a fast, pure-`requests`
    scraper (no slow Selenium needed because `dpns.assam.gov.in` is server-rendered HTML):
      - Iterates over all years in `[start_date, end_date]`.
      - Scrapes both `https://dpns.assam.gov.in/document/extraordinary-<YEAR>?page=<N>`
        (Acts, Ordinances, Statutory Notifications) and `weekly-gazette-<YEAR>?page=<N>`.
      - Extracts issue dates from listing rows, detail pages, and PDF filenames
        (e.g. `no._663_526095-116_dated_20-09-25.pdf` -> `2025-09-20`) to filter by
        `[start_date, end_date]`.
      - The listings are not sorted by date and late uploads land in the next year's
        list (Extraordinary No. 75 of 26-11-2025 sits in extraordinary-2026), so every
        page is walked and the year after the range is scanned too.
    """
    base_domain = "https://dpns.assam.gov.in"
    session = build_http_session(referer=base_domain)
    target_years = years_in_range(start_date, end_date)
    nxt_year = str(int(target_years[-1]) + 1) if target_years else ""
    if nxt_year and int(nxt_year) <= dt.date.today().year:
        target_years = list(target_years) + [nxt_year]
    seen_hashes: Set[str] = set()
    seen_pdf_urls: Set[str] = set()
    metadata_rows: List[Dict[str, str]] = []

    series_templates = [
        ("Extraordinary", "https://dpns.assam.gov.in/document/extraordinary-{year}"),
        ("Weekly", "https://dpns.assam.gov.in/document/weekly-gazette-{year}"),
    ]

    for year in target_years:
        for series_name, url_tpl in series_templates:
            base_list_url = url_tpl.format(year=year)
            print(f"\n  [Assam - {series_name}] Scanning {base_list_url} ({start_date} -> {end_date}) ...")

            for page in range(0, max_pages_per_series):
                list_url = base_list_url if page == 0 else f"{base_list_url}?page={page}"
                try:
                    resp = session.get(list_url, timeout=25)
                    if resp.status_code == 404:
                        break
                    resp.raise_for_status()
                    soup = BeautifulSoup(resp.text, "lxml")
                except Exception as e:
                    print(f"  [WARN] Stopping {series_name} {year} at page {page}: {e}")
                    break

                detail_items: List[Tuple[str, str]] = []
                seen_detail: Set[str] = set()
                # Site moved to "Standardized Website Framework 2.0" (Nov 2026): listings are under
                # /document/<series>-<YEAR> and detail links are /document-details/<slug>, with stray
                # line breaks inside the href, so strip all whitespace before matching.
                for a in soup.find_all("a", href=True):
                    href = re.sub(r"\s+", "", a.get("href") or "")
                    if "/document-details/" not in href and "/documents-detail/" not in href:
                        continue
                    if not href:
                        continue
                    full_det = urljoin(base_domain, href)
                    if full_det not in seen_detail:
                        seen_detail.add(full_det)
                        tr = a.find_parent("tr")
                        row_context = tr.get_text(" ", strip=True) if tr else a.get_text(" ", strip=True)
                        detail_items.append((full_det, row_context))

                if not detail_items:
                    break

                print(f"  [Assam {series_name} {year} - Page {page}] Found {len(detail_items)} detail link(s).")
                page_dates: List[dt.date] = []

                for detail_url, row_context in detail_items:
                    if legislative_only and not is_general_legislative_entry(row_context):
                        continue
                    # Pre-check date from detail URL slug (e.g. 'dated-25-05-26') or row text before fetching detail page
                    pre_date = extract_date_from_text(detail_url) or extract_date_from_text(row_context)
                    if pre_date:
                        page_dates.append(pre_date)
                        if not (start_date <= pre_date <= end_date):
                            continue

                    try:
                        det_resp = session.get(detail_url, timeout=25)
                        if det_resp.status_code != 200:
                            continue
                        det_soup = BeautifulSoup(det_resp.text, "lxml")
                    except Exception:
                        continue

                    pdf_a = det_soup.find("a", href=lambda x: bool(x and ".pdf" in re.sub(r"\s+", "", x).lower()))
                    if not pdf_a:
                        continue

                    pdf_link = sanitize_pdf_url(urljoin(base_domain, re.sub(r"\s+", "", pdf_a["href"])))
                    if pdf_link in seen_pdf_urls:
                        continue
                    seen_pdf_urls.add(pdf_link)

                    det_text = det_soup.get_text(" ", strip=True)
                    # Decode first: "No.%2047%20dated%2025-11-26.pdf" otherwise reads as 2025-11-26
                    # (the "20" of an encoded space glued to the day). Prefer the slug date.
                    raw_fname = unquote(os.path.basename(urlparse(pdf_link).path))
                    issue_date = (
                        pre_date
                        or extract_date_from_text(raw_fname)
                        or extract_date_from_text(row_context)
                        or extract_date_from_text(det_text)
                    )
                    if issue_date:
                        page_dates.append(issue_date)
                    if issue_date and not (start_date <= issue_date <= end_date):
                        continue

                    yr_str = str(issue_date.year) if issue_date else year
                    out_dir = out_root / "Assam" / series_name.lower() / yr_str
                    out_dir.mkdir(parents=True, exist_ok=True)
                    date_prefix = issue_date.isoformat() if issue_date else year
                    fname = safe_filename(f"{date_prefix}_{series_name}_{raw_fname}")
                    dest = out_dir / fname
                    if dest.exists() and dest.stat().st_size > 500:
                        continue

                    try:
                        pr = session.get(pdf_link, timeout=60)
                        if pr.status_code != 200 or not pr.content.startswith(b"%PDF-"):
                            note_failure()
                            continue
                        data = pr.content
                        h = sha256_bytes(data)
                        if h in seen_hashes:
                            continue
                        seen_hashes.add(h)
                        dest.write_bytes(data)
                        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
                        metadata_rows.append(
                            {
                                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                                "state": "Assam",
                                "notification_date": issue_date.isoformat() if issue_date else "",
                                "year": yr_str,
                                "category_or_part": series_name,
                                "filename": fname,
                                "status": "ok",
                                "source_url": pdf_link,
                                "saved_path": str(dest),
                            }
                        )
                        time.sleep(0.3)
                    except Exception as e:
                        print(f"    [FAIL] {fname}: {e}")
                        note_failure()

                time.sleep(0.5)

    return metadata_rows


# ============================================================================
# Internet Archive Fallback (contingency for failed portal downloads)
# Verified live 03-12-2026: all 12 states have `in.gazette.<prefix>*` items on archive.org.
# ============================================================================

FAILURE_COUNTER: Dict[str, int] = {"count": 0}
_failure_lock = threading.Lock()


# ---------------------------------------------------------------------------
# Missing-gazette report. Anything the run knows exists but could not save goes to
# missing_report.csv in the output folder, so the user can see it and fetch it by hand.
# ---------------------------------------------------------------------------
MISSING_REPORT_NAME = "missing_report.csv"
MISSING_FIELDS = ["state", "run_from", "run_to", "gazette_date", "gazette", "problem", "link", "checked_at"]
MISSING_ROWS: List[Dict[str, str]] = []
CURRENT_RUN: Dict[str, str] = {"state": "", "folder": ""}
_LOCAL_NAMES = {
    "fname": ("fname", "filename", "name_override"),
    "url": ("pdf_url", "pdf_link", "used", "url", "download_url", "u", "href"),
    "date": ("issue_date", "row_date", "date_str", "d", "raw_date", "gazette_date"),
    "ident": ("ident", "req_id", "gid", "number", "no"),
}


def note_missing(gazette: str, problem: str, link: str = "", gazette_date: str = "", fname: str = "") -> None:
    with _failure_lock:
        MISSING_ROWS.append(
            {
                "state": CURRENT_RUN["state"],
                "gazette_date": gazette_date,
                "gazette": gazette,
                "problem": problem,
                "link": link,
                "_fname": fname,
            }
        )


def note_failure(gazette: str = "", link: str = "", gazette_date: str = "") -> None:
    """Called by adapters whenever a listed gazette could not be downloaded as a valid PDF.
    Callers rarely pass details, so the file name, link and date are read from the caller's
    local variables (fname, pdf_url, issue_date and the like) for the missing-gazette report."""
    with _failure_lock:
        FAILURE_COUNTER["count"] += 1
    try:
        loc = sys._getframe(1).f_locals
    except Exception:
        loc = {}

    def pick(kind: str) -> str:
        for k in _LOCAL_NAMES[kind]:
            v = loc.get(k)
            if v not in (None, "", b""):
                return v.isoformat() if isinstance(v, (dt.date, dt.datetime)) else str(v)
        return ""

    fname = pick("fname")
    link = link or pick("url")
    if not link.startswith("http"):
        link = ""
    if not gazette_date:
        for k in _LOCAL_NAMES["date"]:
            v = loc.get(k)
            if isinstance(v, (dt.date, dt.datetime)):
                gazette_date = v.isoformat()[:10]
                break
            if isinstance(v, str) and re.fullmatch(r"\d{4}-\d\d-\d\d.*|\d{1,2}[-/.]\d{1,2}[-/.]\d{2,4}", v.strip()):
                gazette_date = v.strip()[:10]
                break
    gazette = gazette or fname or pick("ident")
    if gazette or link:
        note_missing(gazette or link.rsplit("/", 1)[-1], "Listed on the official site, but the download failed",
                     link, gazette_date[:10], fname)
    else:
        note_missing("(unknown)", "Part of the official site's list could not be read, so some gazettes in these dates may be missing")


# Running gazette numbers in the saved file names, per state folder. A hole between two saved
# numbers means a gazette exists that this run did not save. (series, number) groups.
NUMBER_PATTERNS: Dict[str, "re.Pattern[str]"] = {
    "Bihar": re.compile(r"_(?P<s>Extraordinary|Ordinary)_No(?P<n>\d+)\.pdf$"),
    "Jharkhand": re.compile(r"_(?P<s>Extraordinary|Ordinary)_No(?P<n>\d+)\.pdf$"),
    "DNH&DD": re.compile(r"_(?P<s>Extraordinary|Ordinary)_No(?P<n>\d+)\.pdf$"),
    "Madhya Pradesh": re.compile(r"_(?P<s>Extraordinary|Ordinary)_No(?P<n>\d+)\.pdf$"),
    "Mizoram": re.compile(r"_(?P<s>Extraordinary|Ordinary)_No(?P<n>\d+)_"),
    "Manipur": re.compile(r"_(?P<s>EG|WG)_No(?P<n>\d+)\.pdf$"),
    "Puducherry": re.compile(r"_(?P<s>Extraordinary|Ordinary)_(?:Part-[IVX]+_)?No(?P<n>\d+)"),
    "Chandigarh": re.compile(r"_Gazette_No_(?P<n>\d+)\.pdf$"),
    "HP": re.compile(r"_Rajpatra_No_(?P<n>\d+)\.pdf$"),
    "J&K": re.compile(r"_Gazette_No\.(?P<n>\d+)_"),
    "Kerala": re.compile(r"(?P<s>Extraordinary),_Number_(?P<n>\d+)"),
    "Assam": re.compile(r"_(?P<s>Weekly|Extraordinary)_.*?no\._?(?P<n>\d+)", re.IGNORECASE),
    "Tamil Nadu": re.compile(r"_(?P<s>Extraordinary|Ordinary)_(?P<n>\d+)_"),
    "Chhattisgarh": re.compile(r"^IA_chhattisgarh\.(?P<s>eo)\.\d{4}-\d\d-\d\d\.(?P<n>\d+)\.pdf$"),
}
MAX_GAP = 25  # a bigger jump is a numbering restart (1 April, 1 January) or a separate series, not missing files


def numbering_gaps(folder: str, out_root: Path, start_date: dt.date, end_date: dt.date, legislative_only: bool) -> None:
    rx = NUMBER_PATTERNS.get(folder)
    root = out_root / folder
    if rx is None or not root.exists():
        return
    groups: Dict[Tuple[str, int], Dict[int, dt.date]] = {}
    for pth in root.rglob("*.pdf"):
        m = rx.search(pth.name)
        dm = re.search(r"(\d{4})-(\d\d)-(\d\d)", pth.name)
        if not m or not dm:
            continue
        try:
            d = dt.date(int(dm.group(1)), int(dm.group(2)), int(dm.group(3)))
        except ValueError:
            continue
        if not (start_date <= d <= end_date):
            continue
        raw = (m.groupdict().get("s") or "Gazette").lower()
        series = {"eo": "Extraordinary", "eg": "Extraordinary", "wg": "Weekly"}.get(raw, raw.title())
        groups.setdefault((series, d.year), {})[int(m.group("n"))] = d
    why = ("Possible gap: no gazette with this number was saved, though numbers on both sides were. "
           "Check the official site; it may be dated outside these dates or not be online"
           + (", or be a private notice that 'Government notifications only' leaves out." if legislative_only else "."))
    for (series, _yr), nums in sorted(groups.items()):
        ordered = sorted(nums)
        for a, b in zip(ordered, ordered[1:]):
            # Some states do not number in date order; a hole between two numbers whose dates run
            # backwards is almost always a gazette dated outside the chosen dates, so it is not flagged.
            if 1 < b - a <= MAX_GAP and nums[a] <= nums[b]:
                label = f"{series} No. {a + 1}" if b - a == 2 else f"{series} Nos. {a + 1} to {b - 1}"
                note_missing(label, why, "", f"between {nums[a].isoformat()} and {nums[b].isoformat()}")


def finish_missing_report(out_root: Path, folder: str, start_date: dt.date, end_date: dt.date) -> int:
    """Drop entries whose file is now on disk (filled later by Internet Archive or the portal check),
    merge this state's entries into missing_report.csv and print one [MISSING] line each. Returns the count."""
    state = CURRENT_RUN["state"]
    have = {p.name for p in (out_root / folder).rglob("*.pdf")} if (out_root / folder).exists() else set()
    rows, seen = [], set()
    for r in MISSING_ROWS:
        if r["state"] != state or (r.get("_fname") and r["_fname"] in have):
            continue
        key = (r["gazette"], r["problem"], r["link"])
        if key in seen:
            continue
        seen.add(key)
        rows.append(r)
    stamp = dt.datetime.now().isoformat(timespec="seconds")
    path = out_root / MISSING_REPORT_NAME
    kept: List[Dict[str, str]] = []
    if path.exists():
        try:
            with open(path, newline="", encoding="utf-8-sig") as f:
                for old in csv.DictReader(f):
                    # A rerun of the same state and dates replaces that state's earlier entries.
                    if old.get("state") == state and old.get("run_from") == start_date.isoformat() and old.get("run_to") == end_date.isoformat():
                        continue
                    kept.append({k: old.get(k, "") for k in MISSING_FIELDS})
        except Exception:
            kept = []
    for r in rows:
        kept.append({"state": state, "run_from": start_date.isoformat(), "run_to": end_date.isoformat(),
                     "gazette_date": r["gazette_date"], "gazette": r["gazette"], "problem": r["problem"],
                     "link": r["link"], "checked_at": stamp})
    try:
        if kept:
            with open(path, "w", newline="", encoding="utf-8-sig") as f:
                w = csv.DictWriter(f, fieldnames=MISSING_FIELDS)
                w.writeheader()
                w.writerows(kept)
        elif path.exists():
            path.unlink()
    except OSError as e:
        print(f"  [WARN] Could not write {path}: {e}")
    for r in rows:
        print(f"  [MISSING] {state} | {r['gazette_date'] or 'date unknown'} | {r['gazette']} | {r['problem']}"
              + (f" | {r['link']}" if r["link"] else ""))
    print(f"  [MISSING COUNT] {state}: {len(rows)}")
    return len(rows)


# ============================================================================
# Phase 2, Batch A: Ladakh, Goa, Puducherry, Dadra & Nagar Haveli and Daman & Diu
# Each adapter is a listing function (no downloads) plus a shared downloader, so the
# same listing drives both the scraper and the Internet Archive verification.
# ============================================================================

def download_listed_items(
    folder: str,
    items: List[Dict[str, object]],
    out_root: Path,
    session: requests.Session,
    pause: float = 0.3,
) -> List[Dict[str, str]]:
    """Download listed items (url, fname, issue_date, series, label, dept). Skips files already on disk."""
    metadata_rows: List[Dict[str, str]] = []
    seen_hashes: Set[str] = set()
    for it in items:
        issue_date: dt.date = it["issue_date"]  # type: ignore[assignment]
        out_dir = out_root / folder / str(issue_date.year)
        out_dir.mkdir(parents=True, exist_ok=True)
        fname = str(it["fname"])
        dest = out_dir / fname
        if dest.exists() and dest.stat().st_size > 1024:
            continue
        urls = [str(it["url"])] + [str(u) for u in it.get("alt_urls", [])]  # type: ignore[union-attr]
        data, status, used = b"", 0, urls[0]
        for u in urls:
            for attempt in range(1, 4):
                try:
                    pr = session.get(u, timeout=120)
                    status, data, used = pr.status_code, pr.content, u
                    if data[:16].lstrip().startswith(b"%PDF-"):
                        data = data.lstrip()  # Odisha serves two blank lines before %PDF
                    if status in (429, 500, 502, 503, 504):
                        time.sleep(2 * attempt)
                        continue
                    break
                except Exception as e:
                    status, data = 0, str(e).encode()[:200]
                    time.sleep(2 * attempt)
            if status == 200 and data.startswith(b"%PDF-") and len(data) > 1024:
                break
        if not (status == 200 and data.startswith(b"%PDF-") and len(data) > 1024):
            print(f"    [FAIL] {fname}: not a PDF (HTTP {status}, {len(data)} bytes) {used}")
            note_failure()
            continue
        h = sha256_bytes(data)
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        dest.write_bytes(data)
        print(f"    [OK  ] {fname} ({len(data) // 1024} KB)")
        metadata_rows.append(
            {
                "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                "state": folder,
                "notification_date": issue_date.isoformat(),
                "year": str(issue_date.year),
                "category_or_part": f"{it.get('series', '')} | {it.get('label', '')} | {it.get('dept', '')}"[:120],
                "filename": fname,
                "status": "ok",
                "source_url": used,
                "saved_path": str(dest),
            }
        )
        time.sleep(pause)
    return metadata_rows


def _form_fields(soup: BeautifulSoup) -> Dict[str, str]:
    """Hidden and text inputs of an ASP.NET form (image buttons and submits excluded)."""
    fields: Dict[str, str] = {}
    for inp in soup.select("input[name]"):
        if (inp.get("type") or "text").lower() in ("hidden", "text"):
            fields[inp["name"]] = inp.get("value", "")
    return fields


# ---------------------------------------------------------------------------
# Ladakh (egazette.ladakh.gov.in): NIC eGazette software, same as the central eGazette.
# ---------------------------------------------------------------------------
LADAKH_BASE = "https://egazette.ladakh.gov.in"
LADAKH_ID_REGEX = re.compile(r"SG-LD-([A-Z])-(\d{2})(\d{2})(\d{4})-(\d+)")


def ladakh_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. The site keeps the session in the URL ((S(...))) and refuses
    SearchMenu.aspx without a Referer from its own pages. Flow: home -> SearchMenu ->
    "Search by Publish Date" -> dates in dd-MMM-yyyy -> GridView gvGazette, pager Page$N.
    Each PDF sits at /WriteReadData/<year>/<serial>.pdf, the serial being the last part of the
    Gazette ID (SG-LD-E-26112025-1655 -> WriteReadData/2025/1655.pdf). No CAPTCHA.
    Ladakh publishes only Extraordinary gazettes (the weekly section has no entries).
    """
    if session is None:
        session = build_http_session(referer=LADAKH_BASE + "/")
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    try:
        home = session.get(LADAKH_BASE + "/", timeout=60)
        base = home.url.rsplit("/", 1)[0] + "/"
        menu = session.get(base + "SearchMenu.aspx", headers={"Referer": home.url}, timeout=60)
        soup = BeautifulSoup(menu.text, "lxml")
        fields = _form_fields(soup)
        fields["ctl00$ContentPlaceHolder1$btnPublish"] = "Search by Publish Date"
        page = session.post(base + "SearchMenu.aspx", data=fields, headers={"Referer": menu.url}, timeout=60)
        if "txtDateFrom" not in page.text:
            raise RuntimeError(f"publish-date search page not reached ({page.url})")
        search_url = page.url
        soup = BeautifulSoup(page.text, "lxml")
        fields = _form_fields(soup)
        fields["ctl00$ContentPlaceHolder1$txtDateFrom"] = start_date.strftime("%d-%b-%Y")
        fields["ctl00$ContentPlaceHolder1$txtDateTo"] = end_date.strftime("%d-%b-%Y")
        fields["ctl00$ContentPlaceHolder1$ImgSubmit.x"] = "10"
        fields["ctl00$ContentPlaceHolder1$ImgSubmit.y"] = "10"
        res = session.post(search_url, data=fields, headers={"Referer": search_url}, timeout=90)
    except Exception as e:
        print(f"  [ERROR] Ladakh search failed: {e}")
        return items, 0, 1

    total_m = re.search(r"Total No\. of Gazettes\s*:\s*(\d+)", res.text)
    print(f"\n  [Ladakh] Portal reports {total_m.group(1) if total_m else '?'} gazette(s) published {start_date} -> {end_date}.")
    seen_ids: Set[str] = set()
    page_no = 1
    while True:
        soup = BeautifulSoup(res.text, "lxml")
        grid = soup.find("table", id="ContentPlaceHolder1_gvGazette")
        new_rows = 0
        for tr in (grid.find_all("tr") if grid else []):
            tds = tr.find_all("td", recursive=False)
            if len(tds) < 7:
                continue
            cells = [td.get_text(" ", strip=True) for td in tds]
            m = LADAKH_ID_REGEX.search(cells[5])
            if not m or m.group(0) in seen_ids:
                continue
            seen_ids.add(m.group(0))
            new_rows += 1
            gid, kind, serial = m.group(0), m.group(1), m.group(5)
            pub = extract_date_from_text(cells[4]) or dt.date(int(m.group(4)), int(m.group(3)), int(m.group(2)))
            subject, ministry = cells[2], cells[1]
            if legislative_only and not is_general_legislative_entry(subject):
                skipped_private += 1
                continue
            yr = int(m.group(4))
            label = "Extraordinary" if kind == "E" else "Weekly"
            items.append(
                {
                    "series": label,
                    "issue_date": pub,
                    "label": subject[:80],
                    "dept": ministry,
                    "url": f"{LADAKH_BASE}/WriteReadData/{yr}/{serial}.pdf",
                    "alt_urls": [f"{LADAKH_BASE}/WriteReadData/{y}/{serial}.pdf" for y in (yr - 1, yr + 1)],
                    "fname": safe_filename(f"{pub.isoformat()}_{label}_{gid}_{subject[:70]}"),
                    "key": gid,
                    "match": rf"(?:SG-LD-[A-Z]-\d{{8}}-{serial}|ladakh\.\d{{4}}-\d{{2}}-\d{{2}}\.{serial})(?!\d)",
                }
            )
        if not new_rows:
            break
        page_no += 1
        if f"Page${page_no}" not in res.text or page_no > 300:
            break
        fields = _form_fields(soup)
        fields["__EVENTTARGET"] = "ctl00$ContentPlaceHolder1$gvGazette"
        fields["__EVENTARGUMENT"] = f"Page${page_no}"
        try:
            res = session.post(search_url, data=fields, headers={"Referer": search_url}, timeout=90)
        except Exception as e:
            print(f"  [ERROR] Ladakh page {page_no} failed: {e}")
            failures += 1
            break
    print(f"  [Ladakh] {len(items)} item(s) listed; {skipped_private} private skipped.")
    return items, skipped_private, failures


def scrape_ladakh(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=LADAKH_BASE + "/")
    items, _priv, failures = ladakh_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Ladakh", items, out_root, session)


# ---------------------------------------------------------------------------
# Goa (goaprintingpress.gov.in)
# ---------------------------------------------------------------------------
GOA_BASE = "https://goaprintingpress.gov.in"
GOA_RESULT_CAP = 35


def goa_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. GET /search-e-gazettes-by-date/?task=search_by_date&Itemid=177
    &series=ALL&type=ALL&sdate=DD-MM-YYYY&edate=DD-MM-YYYY&action=search. A query returns at
    most 35 rows with no pager (November 2025 as one query: 35 rows; day by day: 46), so the
    adapter asks for one week at a time and splits any week that hits the cap into single days.
    Files: /downloads/<2526>/<2526-34-SI-OG.pdf>, i.e. series SI/SII/SIII and type OG (weekly),
    EOG-n (extraordinary) or SUG-n (supplementary).
    Default mode keeps all three series. Series III carries the private notices (change of name,
    notarial deeds of succession), but also government material ("By order and in the name of
    the Governor" appears in 9 Series III issues in Oct-Dec 2025, plus Town and Country Planning
    and Village Panchayat notices), and each issue is one compiled PDF that cannot be split.
    """
    if session is None:
        session = build_http_session(referer=GOA_BASE + "/")
    url = f"{GOA_BASE}/search-e-gazettes-by-date/"
    items: List[Dict[str, object]] = []
    seen: Set[str] = set()
    failures = 0

    def query(a: dt.date, b: dt.date) -> Optional[List[Tuple[str, str, str, str, str]]]:
        params = {"task": "search_by_date", "Itemid": "177", "series": "ALL", "type": "ALL",
                  "sdate": a.strftime("%d-%m-%Y"), "edate": b.strftime("%d-%m-%Y"), "action": "search"}
        for attempt in range(1, 4):
            try:
                r = session.get(url, params=params, timeout=60)
                r.raise_for_status()
                break
            except Exception:
                time.sleep(2 * attempt)
        else:
            return None
        soup = BeautifulSoup(r.text, "lxml")
        table = soup.find("table")
        out = []
        for tr in (table.find_all("tr")[1:] if table else []):
            tds = tr.find_all("td")
            a_pdf = next((x for x in tr.find_all("a", href=True) if "/downloads/" in x["href"] and x["href"].lower().endswith(".pdf")), None)
            if len(tds) < 6 or not a_pdf:
                continue
            out.append((tds[0].get_text(strip=True), tds[1].get_text(" ", strip=True), tds[2].get_text(strip=True),
                        tds[3].get_text(strip=True), urljoin(GOA_BASE + "/", a_pdf["href"].strip())))
        return out

    windows: List[Tuple[dt.date, dt.date]] = []
    d = start_date
    while d <= end_date:
        windows.append((d, min(d + dt.timedelta(days=6), end_date)))
        d += dt.timedelta(days=7)
    print(f"\n  [Goa] Searching {start_date} -> {end_date} one week at a time ...")
    while windows:
        a, b = windows.pop(0)
        rows = query(a, b)
        if rows is None:
            print(f"  [WARN] Goa search failed for {a} -> {b}")
            failures += 1
            continue
        if len(rows) >= GOA_RESULT_CAP:
            if a == b:
                print(f"  [WARN] Goa returned the {GOA_RESULT_CAP}-row cap for the single day {a}; some files may be missing.")
                failures += 1
            else:
                windows[0:0] = [(a + dt.timedelta(days=i), a + dt.timedelta(days=i)) for i in range((b - a).days + 1)]
                continue
        for gaz_no, pub_txt, series, gtype, pdf_url in rows:
            doc = os.path.basename(urlparse(pdf_url).path)
            if doc in seen:
                continue
            seen.add(doc)
            pub = extract_date_from_text(pub_txt)
            if not pub or not (start_date <= pub <= end_date):
                continue
            items.append(
                {
                    "series": f"Series {series.replace('S', '', 1)}",
                    "issue_date": pub,
                    "label": gtype,
                    "dept": f"Gazette No {gaz_no}",
                    "url": sanitize_pdf_url(pdf_url),
                    "fname": safe_filename(f"{pub.isoformat()}_{doc}"),
                    "key": os.path.splitext(doc)[0],
                }
            )
        time.sleep(0.2)
    print(f"  [Goa] {len(items)} gazette file(s) listed.")
    return items, 0, failures


def scrape_goa(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=GOA_BASE + "/")
    items, _priv, failures = goa_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Goa", items, out_root, session)


# ---------------------------------------------------------------------------
# Puducherry (styandptg.py.gov.in, Directorate of Stationery and Printing)
# ---------------------------------------------------------------------------
PY_BASE = "https://styandptg.py.gov.in"
PY_MONTHS = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]
PY_TYPES = [
    ("ordinary", "Ordinary"),
    ("exordinary1", "Extraordinary_Part-I"),
    ("exordinaryII", "Extraordinary_Part-II"),
    ("supple", "Supplementary"),
]


def _py_slug(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")


def puducherry_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. Static monthly index pages:
      /<YYYY>/ordinary<mon><yy>.html, exordinary1..., exordinaryII..., supple...
    with rows Issue No | Date of Issue (DD.MM.YYYY) | Contents, and relative PDF links.
    Extraordinary and Supplementary rows carry one PDF each; the default filter checks Contents.
    Ordinary (weekly) rows carry the full issue ("OG No.46 ...") plus one PDF per section
    (Notifications, Dangerous Establishment, Tender, Acquisition of certain lands, Announcement ...).
    The Announcement section is the private part (affidavits for change of name), so default mode
    takes every section except Announcement, and unfiltered mode takes the full issue only.
    Blank-text links in the rows point at stale files from other issues and are ignored.
    """
    if session is None:
        session = build_http_session(referer=PY_BASE + "/")
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    seen_urls: Set[str] = set()
    months: List[Tuple[int, int]] = []
    y, m = start_date.year, start_date.month
    while (y, m) <= (end_date.year, end_date.month):
        months.append((y, m))
        y, m = (y + 1, 1) if m == 12 else (y, m + 1)

    for (yr, mo) in months:
        for prefix, label in PY_TYPES:
            page_url, html_text = "", ""
            for ext in (".html", ".htm"):
                cand = f"{PY_BASE}/{yr}/{prefix}{PY_MONTHS[mo - 1]}{str(yr)[2:]}{ext}"
                try:
                    r = session.get(cand, timeout=60)
                except Exception:
                    continue
                if r.status_code == 200 and "<table" in r.text.lower():
                    page_url, html_text = cand, r.text
                    break
            if not page_url:
                continue  # months without that gazette type (e.g. no supplementary) have no page
            soup = BeautifulSoup(html_text, "lxml")
            tables = sorted(soup.find_all("table"), key=lambda t: len(t.find_all("tr")), reverse=True)
            if not tables:
                continue
            for tr in tables[0].find_all("tr")[1:]:
                # Data rows use <th> cells (verified 03-12-2026), so read th and td together.
                tds = tr.find_all(["th", "td"], recursive=False)
                if len(tds) < 2:
                    continue
                issue = tds[0].get_text(strip=True)
                row_date = extract_date_from_text(tds[1].get_text(" ", strip=True))
                if not issue.isdigit() or not row_date or not (start_date <= row_date <= end_date):
                    continue
                contents = tds[2].get_text(" ", strip=True) if len(tds) > 2 else ""
                links = [(a.get_text(" ", strip=True), a["href"].strip()) for a in tr.find_all("a", href=True)
                         if a["href"].lower().split("?")[0].endswith(".pdf")]
                yyyy = str(row_date.year)
                if prefix == "ordinary":
                    in_issue = [(t, h) for t, h in links if t and re.search(rf"/0*{issue}/", unquote(h))]
                    full = [(t, h) for t, h in in_issue if re.match(r"\s*OG\s*No", t, re.IGNORECASE)]
                    sections = [(t, h) for t, h in in_issue if (t, h) not in full]
                    if legislative_only:
                        chosen = [(t, h) for t, h in sections if not re.search(r"announce", t, re.IGNORECASE)]
                        skipped_private += len(sections) - len(chosen)
                        if not sections:
                            chosen = full  # no separate sections: the full issue is all there is
                    else:
                        chosen = full or sections
                    for t, h in chosen:
                        part = "combined" if (t, h) in full else _py_slug(t)
                        items.append(
                            {
                                "series": "Ordinary",
                                "issue_date": row_date,
                                "label": t[:60],
                                "dept": f"Issue {issue}",
                                "url": sanitize_pdf_url(urljoin(page_url, h)),
                                "fname": safe_filename(f"{row_date.isoformat()}_Ordinary_No{issue}_{part}"),
                                "key": f"{yyyy}-Ordinary-{issue}-{part}",
                                "match": rf"{yyyy}-\d\d-\d\d[._](?:Ordinary_No{issue}_{re.escape(part)}|ordinary-issue-{issue}-{re.escape(part)})(?![a-z0-9-])",
                            }
                        )
                else:
                    if legislative_only and not is_general_legislative_entry(contents):
                        skipped_private += 1
                        continue
                    ia_kind = {"exordinary1": "extraordinary-i", "exordinaryII": "extraordinary-ii", "supple": "supplementary"}[prefix]
                    for t, h in links[:1]:
                        items.append(
                            {
                                "series": label.replace("_", " "),
                                "issue_date": row_date,
                                "label": contents[:80],
                                "dept": contents.split(":", 1)[0][:60],
                                "url": sanitize_pdf_url(urljoin(page_url, h)),
                                "fname": safe_filename(f"{row_date.isoformat()}_{label}_No{issue}"),
                                "key": f"{yyyy}-{label}-{issue}",
                                "match": rf"{yyyy}-\d\d-\d\d[._](?:{re.escape(label)}_No{issue}|{ia_kind}-issue-{issue})(?!\d)",
                            }
                        )
            time.sleep(0.2)

    unique: List[Dict[str, object]] = []
    for it in items:
        if it["url"] not in seen_urls:
            seen_urls.add(str(it["url"]))
            unique.append(it)
    print(f"\n  [Puducherry] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_puducherry(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=PY_BASE + "/")
    items, _priv, failures = puducherry_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Puducherry", items, out_root, session)


# ---------------------------------------------------------------------------
# Dadra & Nagar Haveli and Daman & Diu (ddd.gov.in, S3WaaS)
# ---------------------------------------------------------------------------
DNHDD_LIST = "https://ddd.gov.in/document-category/official-gazette/"
DNHDD_EXTRA_REGEX = re.compile(r"Extra\s*-?\s*Ordinary\s*(?:No\.?|Number)?\s*:?\s*(\d+)", re.IGNORECASE)
DNHDD_SERIES_REGEX = re.compile(r"Series\s*-?\s*(III|II|I|3|2|1)\b\s*(?:No\.?|Number)?\s*:?\s*(\d+)", re.IGNORECASE)


def dnhdd_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
    max_pages: int = 300,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. S3WaaS category page, 12 rows a page, newest first:
    Title ("OFFICIAL GAZETTE : Extra Ordinary No. 156" / "Series II No. 40") | Date (DD/MM/YYYY) |
    PDF on cdnbbsr.s3waas.gov.in. November 2025 on the portal matched Internet Archive exactly
    (15 items). Series III carries notary advertisements (deeds of succession); it is kept in
    default mode because each issue is one compiled PDF and the series is not defined as
    private-only. The order is not strictly by date, so the scan stops only after two pages
    in a row are entirely older than the start date.
    """
    if session is None:
        session = build_http_session(referer=DNHDD_LIST)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    old_pages = 0
    roman = {"1": "I", "2": "II", "3": "III"}
    print(f"\n  [DNH&DD] Scanning {DNHDD_LIST} ({start_date} -> {end_date}) ...")
    for page in range(1, max_pages + 1):
        url = DNHDD_LIST if page == 1 else f"{DNHDD_LIST}page/{page}/"
        r = None
        for attempt in range(1, 4):
            try:
                r = session.get(url, timeout=60)
                if r.status_code == 404:
                    break
                r.raise_for_status()
                break
            except Exception:
                r = None
                time.sleep(2 * attempt)
        if r is None:
            print(f"  [WARN] DNH&DD page {page} failed after 3 tries.")
            failures += 1
            break
        if r.status_code == 404:
            break
        soup = BeautifulSoup(r.text, "lxml")
        dates: List[dt.date] = []
        for tr in soup.select("table tr")[1:]:
            tds = tr.find_all("td")
            if len(tds) < 2:
                continue
            title = re.sub(r"\s+", " ", tds[0].get_text(" ", strip=True))
            title = re.sub(r"Accessible Version.*$", "", title).strip()
            row_date = extract_date_from_text(tds[1].get_text(" ", strip=True))
            a = next((x for x in tr.find_all("a", href=True) if x["href"].lower().split("?")[0].endswith(".pdf")), None)
            if not row_date:
                continue
            dates.append(row_date)
            if not (start_date <= row_date <= end_date) or not a:
                continue
            if legislative_only and not is_general_legislative_entry(title):
                skipped_private += 1
                continue
            yyyy = str(row_date.year)
            me, ms = DNHDD_EXTRA_REGEX.search(title), DNHDD_SERIES_REGEX.search(title)
            if me:
                n = str(int(me.group(1)))
                series, fname = "Extraordinary", f"{row_date.isoformat()}_Extraordinary_No{n}"
                match = rf"{yyyy}-\d\d-\d\d[._](?:Extraordinary_No0*{n}|extraordinary-0*{n})(?!\d)"
            elif ms:
                rn, n = roman.get(ms.group(1), ms.group(1).upper()), str(int(ms.group(2)))
                series, fname = f"Series {rn}", f"{row_date.isoformat()}_Series_{rn}_No{n}"
                match = rf"{yyyy}-\d\d-\d\d[._](?:Series_{rn}_No0*{n}|ordinary-{rn.lower()}-0*{n})(?!\d)"
            else:
                series, fname, match = "Other", f"{row_date.isoformat()}_{title[:70]}", ""
            item: Dict[str, object] = {
                "series": series,
                "issue_date": row_date,
                "label": title[:80],
                "dept": "",
                "url": sanitize_pdf_url(a["href"].strip()),
                "fname": safe_filename(fname),
                "key": fname,
            }
            if match:
                item["match"] = match
            items.append(item)
        if not dates:
            break
        if max(dates) < start_date:
            old_pages += 1
            if old_pages >= 2:
                break
        else:
            old_pages = 0
        time.sleep(0.25)
    seen: Set[str] = set()
    unique = [it for it in items if not (str(it["url"]) in seen or seen.add(str(it["url"])))]
    print(f"  [DNH&DD] {len(unique)} gazette(s) listed; {skipped_private} private skipped.")
    return unique, skipped_private, failures


def scrape_dnhdd(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=DNHDD_LIST)
    items, _priv, failures = dnhdd_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("DNH&DD", items, out_root, session)


# ============================================================================
# Phase 2, Batch B: Madhya Pradesh, Tamil Nadu, Meghalaya, Nagaland
# Same shape as Batch A: a listing function (no downloads) plus a scraper that feeds the shared
# downloader, so one listing drives both the download and the Internet Archive verification.
# ============================================================================

def _http_text(
    session: requests.Session,
    url: str,
    method: str = "get",
    data: Optional[Dict[str, str]] = None,
    headers: Optional[Dict[str, str]] = None,
    tries: int = 4,
    timeout: int = 60,
) -> Tuple[str, int]:
    """(text, status). status 200 = ok, 404/410 = the page does not exist, 0 = every attempt failed.
    The body is decoded as UTF-8 on purpose: requests guesses ISO-8859-1 for pages without a charset
    header, which garbles the Hindi category names that Madhya Pradesh uses."""
    for attempt in range(1, tries + 1):
        try:
            r = session.request(method.upper(), url, data=data, headers=headers, timeout=timeout)
            if r.status_code == 200:
                return r.content.decode("utf-8", errors="replace"), 200
            if r.status_code in (404, 410):
                return "", r.status_code
        except Exception:
            pass
        time.sleep(1.5 * attempt)
    return "", 0


def _dedupe_fnames(items: List[Dict[str, object]]) -> List[Dict[str, object]]:
    """Drop repeated URLs, and keep file names unique when two different PDFs would share one."""
    seen_urls: Set[str] = set()
    used: Dict[str, int] = {}
    out: List[Dict[str, object]] = []
    for it in items:
        url = str(it["url"])
        if url in seen_urls:
            continue
        seen_urls.add(url)
        fname = str(it["fname"])
        if fname.lower() in used:
            used[fname.lower()] += 1
            stem = re.sub(r"\.pdf$", "", fname, flags=re.IGNORECASE)
            tail = re.sub(r"[^A-Za-z0-9]+", "-", unquote(url.rsplit("/", 1)[-1]).rsplit(".", 1)[0]).strip("-")
            it = dict(it, fname=safe_filename(f"{stem}_{tail}"))
        else:
            used[fname.lower()] = 1
        out.append(it)
    return out


_MONTH_ABBR = ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]


# ---------------------------------------------------------------------------
# Nagaland (govtpress.nagaland.gov.in): WordPress. One combined PDF per fortnightly issue.
# ---------------------------------------------------------------------------
NAGALAND_API = "https://govtpress.nagaland.gov.in/wp-json/wp/v2/posts"
# Archive-post titles ("eGazette 2024") list a whole year of PDFs; recent issues also get a post of
# their own ("eGazette 13 November 2026"). Two files are mislabelled on the portal itself.
NAGALAND_DATE_OVERRIDES: Dict[str, dt.date] = {
    # In the 2024 archive post, between 31-Aug and 30-Sep 2024; the file name says 2023 by mistake.
    "mastercopy-13-sept-2023-copy.pdf": dt.date(2024, 9, 13),
}
_NL_SEP = r"[-._ ]*"
_NL_MON = r"(?<![a-z])(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]{0,6}(?![a-z])"
NAGALAND_POST_DATE_REGEX = re.compile(r"(\d{1,2})(?:st|nd|rd|th)?\s+([A-Za-z]{3,9})\.?\s+(20\d\d)")
NAGALAND_ARCHIVE_TITLE_REGEX = re.compile(r"^\s*e\s*-?\s*gazette\s+(20\d\d)\s*$", re.IGNORECASE)


def _nl_year(text: Optional[str], default: Optional[int]) -> Optional[int]:
    if not text:
        return default
    y = int(text)
    return y + 2000 if y < 100 else y


def nagaland_date_from_name(name: str, default_year: Optional[int]) -> Optional[dt.date]:
    """
    Date of an issue from its PDF file name. The names are free text: 15-jan-22-Mastercopy,
    mastercopy-21-Dec24_compressed, Nov.302017, Nov29-Mastercopy, 31july2018-1, June30-2018,
    13-October, mastercopy-31st-May. The year falls back to the year of the archive post.
    """
    override = NAGALAND_DATE_OVERRIDES.get(unquote(name).rsplit("/", 1)[-1].lower())
    if override:
        return override
    stem = re.sub(r"\.pdf$", "", unquote(name).rsplit("/", 1)[-1], flags=re.IGNORECASE).lower()
    day = mon = year = None
    # 1. day before month: 15-jan-22, 21-Dec24, 13Dec-2019, 15th-Nov2017, 31july2018, 13-October
    m = re.search(rf"(?<![0-9])(\d{{1,2}})(?:st|nd|rd|th)?{_NL_SEP}{_NL_MON}(?:{_NL_SEP}(\d{{4}}|\d{{2}})(?![0-9]))?", stem)
    if m:
        day, mon, year = int(m.group(1)), m.group(2), _nl_year(m.group(3), default_year)
    else:
        # 2. month and a six digit run: Nov.302017 is 30 Nov 2017
        m = re.search(rf"{_NL_MON}{_NL_SEP}(\d{{2}})(\d{{4}})(?![0-9])", stem)
        if m:
            day, mon, year = int(m.group(2)), m.group(1), int(m.group(3))
        else:
            # 3. month before day: Nov29, December-22-2017, june-30, sept-28-2017, July-15
            m = re.search(rf"{_NL_MON}{_NL_SEP}(\d{{1,2}})(?:st|nd|rd|th)?(?![0-9])(?:{_NL_SEP}(\d{{4}}))?", stem)
            if m:
                day, mon, year = int(m.group(2)), m.group(1), _nl_year(m.group(3), default_year)
    if day is None or mon is None or year is None:
        return None
    try:
        return dt.date(year, _MONTH_ABBR.index(mon) + 1, day)
    except ValueError:
        return None


def nagaland_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. The WordPress REST API returns every post in one call with
    per_page=100 (66 posts); it fails now and then, so each call is retried. Each issue is ONE
    combined PDF (government notifications and the private notices together), so default mode and
    --include-all take the same files: there is no listing-level split to apply.
    """
    if session is None:
        session = build_http_session(referer="https://govtpress.nagaland.gov.in/")
    posts: List[Dict[str, object]] = []
    failures = 0
    page = 1
    while True:
        text, status = _http_text(
            session, f"{NAGALAND_API}?per_page=100&page={page}&_fields=id,date,title,content", tries=6
        )
        if status != 200:
            if page == 1 or status == 0:
                failures += 1
            break
        try:
            import json as _json
            batch = _json.loads(text)
        except ValueError:
            failures += 1
            break
        if not isinstance(batch, list) or not batch:
            break
        posts.extend(batch)
        if len(batch) < 100:
            break
        page += 1

    candidates: List[Tuple[dt.date, str, str]] = []  # (date, url, file stem)
    dated_urls: Set[str] = set()
    archive_posts: List[Tuple[int, List[str]]] = []
    for p in posts:
        title = html.unescape(str((p.get("title") or {}).get("rendered", ""))).strip()  # type: ignore[union-attr]
        content = str((p.get("content") or {}).get("rendered", ""))  # type: ignore[union-attr]
        if "gazette" not in title.lower():
            continue
        hrefs: List[str] = []
        for a in BeautifulSoup(content, "lxml").find_all("a", href=True):
            h = a["href"].strip()
            if h.lower().split("?")[0].endswith(".pdf") and h not in hrefs:
                hrefs.append(h)
        am = NAGALAND_ARCHIVE_TITLE_REGEX.match(title)
        if am:
            archive_posts.append((int(am.group(1)), hrefs))
            continue
        tm = NAGALAND_POST_DATE_REGEX.search(title)
        if not tm or tm.group(2).lower()[:3] not in _MONTH_ABBR:
            continue
        try:
            d = dt.date(int(tm.group(3)), _MONTH_ABBR.index(tm.group(2).lower()[:3]) + 1, int(tm.group(1)))
        except ValueError:
            continue
        for h in hrefs[:1]:
            candidates.append((d, h, unquote(h.rsplit("/", 1)[-1])))
            dated_urls.add(h)
    for year, hrefs in archive_posts:
        for h in hrefs:
            if h in dated_urls:
                continue  # the issue's own post gave its date already
            d = nagaland_date_from_name(h, year)
            if d is None:
                print(f"    [Nagaland] could not read a date from {unquote(h.rsplit('/', 1)[-1])}; skipped")
                continue
            candidates.append((d, h, unquote(h.rsplit("/", 1)[-1])))

    items: List[Dict[str, object]] = []
    for d, url, stem in sorted(candidates, key=lambda c: (c[0], c[2])):
        if not (start_date <= d <= end_date):
            continue
        iso = d.isoformat()
        items.append(
            {
                "series": "Combined issue",
                "issue_date": d,
                "label": re.sub(r"\.pdf$", "", stem, flags=re.IGNORECASE)[:60],
                "dept": "Nagaland Government Press",
                "url": sanitize_pdf_url(url),
                "fname": safe_filename(f"{iso}_Nagaland_{re.sub(r'.pdf$', '', stem, flags=re.IGNORECASE)}"),
                "key": f"{iso}-Nagaland",
                "match": rf"(?:{iso}_Nagaland_|nagaland\.{iso}\.gazette)",
            }
        )
    unique = _dedupe_fnames(items)
    print(f"\n  [Nagaland] {len(unique)} file(s) listed for {start_date} -> {end_date}; one combined PDF per issue, so no private part is split off.")
    return unique, 0, failures


def scrape_nagaland(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer="https://govtpress.nagaland.gov.in/")
    items, _priv, failures = nagaland_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Nagaland", items, out_root, session)


# ---------------------------------------------------------------------------
# Meghalaya (megpns.gov.in): static year pages, one link per PDF.
# ---------------------------------------------------------------------------
MEGHALAYA_BASE = "https://megpns.gov.in/gazette/"
MEGHALAYA_FILE_REGEX = re.compile(r"(?:^|/)(\d{2})-(\d{2})-(\d{2}|\d{4})-([A-Za-z]+)\.pdf$", re.IGNORECASE)


def meghalaya_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. /gazette/gazette_<YYYY>.html lists every PDF of the year as
    <a href="2025/11/03-11-25-X.pdf">. The date is in the file name (DD-MM-YY or DD-MM-YYYY), followed by
    the part: X = Extraordinary, I, IIA, IIB, III and IX (Ordinary). The folder month can disagree with
    the file (2025/12/22-01-26-I.pdf), so the file name decides. All parts are kept in both modes:
    Part IX carries private notices (affidavits) mixed in with government ones, and there is no
    separate listing to tell them apart.
    """
    if session is None:
        session = build_http_session(referer=MEGHALAYA_BASE)
    items: List[Dict[str, object]] = []
    failures = 0
    for yr in range(start_date.year, end_date.year + 1):
        page_url = f"{MEGHALAYA_BASE}gazette_{yr}.html"
        text, status = _http_text(session, page_url)
        if status in (404, 410):
            continue
        if status != 200:
            failures += 1
            continue
        soup = BeautifulSoup(text, "lxml")
        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            m = MEGHALAYA_FILE_REGEX.search(href)
            if not m:
                continue
            dd, mm, yy, part = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4).upper()
            try:
                d = dt.date(yy + 2000 if yy < 100 else yy, mm, dd)
            except ValueError:
                continue
            if not (start_date <= d <= end_date):
                continue
            iso = d.isoformat()
            items.append(
                {
                    "series": "Extraordinary" if part == "X" else "Ordinary",
                    "issue_date": d,
                    "label": f"Part {part}",
                    "dept": "Meghalaya Government Press",
                    "url": sanitize_pdf_url(urljoin(page_url, href)),
                    "fname": safe_filename(f"{iso}_Meghalaya_Part-{part}"),
                    "key": f"{iso}-{part}",
                    "match": rf"{iso}(?:_Meghalaya_Part-{part}|\.{part})(?![A-Za-z0-9-])",
                }
            )
    items.sort(key=lambda it: (it["issue_date"], str(it["label"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Meghalaya] {len(unique)} file(s) listed for {start_date} -> {end_date}; all parts kept (Part IX mixes private notices with government ones).")
    return unique, 0, failures


def scrape_meghalaya(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=MEGHALAYA_BASE)
    items, _priv, failures = meghalaya_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Meghalaya", items, out_root, session)


# ---------------------------------------------------------------------------
# Tamil Nadu (stationeryprinting.tn.gov.in): PHP pages with base64 query values.
# ---------------------------------------------------------------------------
TN_BASE = "https://www.stationeryprinting.tn.gov.in/"
TN_WEEKLY_REGEX = re.compile(r"(\d+)\s*dated:\s*(\d{2}-\d{2}-\d{4})", re.IGNORECASE)
TN_PART_SIX_FOUR_REGEX = re.compile(r"\bPart\s*VI\b[\s\-]*Section\s*4\b(?![0-9A-Za-z])", re.IGNORECASE)


def _tn_b64(value: str) -> str:
    return base64.b64encode(value.encode("ascii")).decode("ascii")


def _tn_names(stem: str, kind: str) -> Tuple[str, str, str, str]:
    """(issue, part, section, suffix) from a Tamil Nadu PDF stem such as 52_II_2_A_Sup_2025, 1_VI_3a_2025
    or 871_Ex_II_2_2025 (Extraordinary issues carry an extra 'Ex' token)."""
    stem = re.sub(r"\s+", "", unquote(stem))
    tokens = re.sub(r"_(?:19|20)\d\d$", "", stem).split("_")
    if kind == "Extraordinary" and len(tokens) > 1 and tokens[1].lower() == "ex":
        tokens = [tokens[0]] + tokens[2:]
    issue = tokens[0] if tokens else ""
    part = tokens[1] if len(tokens) > 1 else ""
    rest = tokens[2:]
    section = rest[0] if rest and re.fullmatch(r"\d+[A-Za-z]?", rest[0]) else ""
    suffix = "-".join(rest[1:] if section else rest)
    return issue, part, section, suffix


def _tn_item(kind: str, d: dt.date, url: str, stem: str, label: str, dept: str) -> Dict[str, object]:
    issue, part, section, suffix = _tn_names(stem, kind)
    tail = f"Part-{part}" + (f"_Section-{section}" if section else "") + (f"-{suffix}" if suffix else "")
    iso = d.isoformat()
    number = str(int(issue)) if issue.isdigit() else issue
    return {
        "series": kind,
        "issue_date": d,
        "label": label[:60],
        "dept": dept[:60] or f"Issue {number}",
        "url": sanitize_pdf_url(url),
        "fname": safe_filename(f"{iso}_{kind}_{number}_{tail}"),
        "key": f"{iso}-{kind}-{number}-{tail}",
        "match": rf"{iso}[._]{kind}_0*{re.escape(number)}_{re.escape(tail)}(?![A-Za-z0-9\-])",
    }


def tamilnadu_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026.
    Weekly (Ordinary) gazette: Gazette_Publications_2008.php?id=<base64 year> lists the issues, each linking to
    gazette_list_details.php?id=<base64 issue>&date=<base64 yyyy-mm-dd>, whose table has one PDF per part
    and section at gazette\\<year>\\<issue>_<part>_<section>.pdf (backslashes in the href).
    Extraordinary: extra_ordinary_lists.php?id=<base64 year> is one table, a row per PDF
    (issue no, DD-MM-YYYY, link to extraordinary/<year>/<issue>_Ex_<part>_<section>_<year>.pdf).
    Default mode drops only Part VI Section 4 of the weekly issue (change of name, private advertisements);
    every Extraordinary PDF is kept. Rows inside HTML comments are old links and are ignored.
    """
    if session is None:
        session = build_http_session(referer=TN_BASE + "archives.php")
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0

    for yr in range(start_date.year, end_date.year + 1):
        # ---- weekly issues
        text, status = _http_text(session, f"{TN_BASE}Gazette_Publications_2008.php?id={_tn_b64(str(yr))}")
        if status == 200:
            issues: List[Tuple[dt.date, str, str]] = []
            linked: Dict[int, dt.date] = {}
            for a in BeautifulSoup(text, "lxml").find_all("a", href=True):
                href = a["href"].strip()
                if not href.startswith("gazette_list_details.php"):
                    continue
                m = TN_WEEKLY_REGEX.search(a.get_text(" ", strip=True))
                if not m:
                    continue
                d = extract_date_from_text(m.group(2))
                if d and m.group(1).isdigit():
                    linked[int(m.group(1))] = d
                if d and start_date <= d <= end_date:
                    issues.append((d, m.group(1), urljoin(TN_BASE, html.unescape(href))))
            # The year page sometimes leaves an issue unlinked (No. 47 of 26-11-2025), though its
            # detail page works. Probe each missing number once, dated a week after the issue before it.
            pre_fetched: Dict[str, str] = {}
            if linked:
                last_no = max(linked)
                horizon = min(end_date, dt.date.today())
                expected_last = last_no + max(0, (horizon - linked[last_no]).days // 7)
                for no in range(1, expected_last + 1):
                    if no in linked:
                        continue
                    below = max((k for k in linked if k < no), default=None)
                    above = min((k for k in linked if k > no), default=None)
                    if below is not None:
                        guess = linked[below] + dt.timedelta(days=7 * (no - below))
                    elif above is not None:
                        guess = linked[above] - dt.timedelta(days=7 * (above - no))
                    else:
                        continue
                    # The detail page ignores the date value and echoes it back, so the date
                    # comes from the weekly cadence of the neighbouring issues.
                    for cand in (guess,):
                        if not (start_date <= cand <= end_date):
                            continue
                        url = f"{TN_BASE}gazette_list_details.php?id={_tn_b64(str(no))}&date={_tn_b64(cand.isoformat())}"
                        ptext, pstatus = _http_text(session, url)
                        if pstatus != 200:
                            continue
                        pdfs = [x["href"] for x in BeautifulSoup(ptext, "lxml").select("table a[href]")
                                if x["href"].strip().lower().endswith(".pdf")]
                        if any(re.match(rf"0*{no}_", h.replace("\\", "/").rsplit("/", 1)[-1]) for h in pdfs):
                            print(f"  [Tamil Nadu] Issue {no} ({cand}) is not linked on the year page; found it directly.")
                            issues.append((cand, str(no), url))
                            pre_fetched[url] = ptext
                            break
                        time.sleep(0.2)
            for d, number, detail_url in sorted(set(issues)):
                if detail_url in pre_fetched:
                    dtext, dstatus = pre_fetched[detail_url], 200
                else:
                    dtext, dstatus = _http_text(session, detail_url)
                if dstatus != 200:
                    failures += 1
                    continue
                for a in BeautifulSoup(dtext, "lxml").select("table a[href]"):
                    href = a["href"].strip().replace("\\", "/")
                    if not href.lower().endswith(".pdf"):
                        continue
                    label = re.sub(r"^\s*\d+\s*-\s*", "", a.get_text(" ", strip=True))
                    stem = href.rsplit("/", 1)[-1][:-4]
                    if legislative_only and (TN_PART_SIX_FOUR_REGEX.search(label) or re.match(r"^\d+_VI_4(?:_|$)", stem)):
                        skipped_private += 1
                        continue
                    items.append(_tn_item("Ordinary", d, urljoin(TN_BASE, href), stem, label, f"Issue {number}"))
                time.sleep(0.2)
        elif status not in (404, 410):
            failures += 1

        # ---- extraordinary issues
        text, status = _http_text(session, f"{TN_BASE}extra_ordinary_lists.php?id={_tn_b64(str(yr))}", timeout=120)
        if status == 200:
            for tr in BeautifulSoup(text, "lxml").find_all("tr"):
                tds = tr.find_all("td", recursive=False)
                a = tr.find("a", href=True)
                if len(tds) < 3 or a is None or not a["href"].lower().split("?")[0].endswith(".pdf"):
                    continue
                d = extract_date_from_text(tds[1].get_text(" ", strip=True))
                if not d or not (start_date <= d <= end_date):
                    continue
                href = a["href"].strip().replace("\\", "/")
                stem = href.rsplit("/", 1)[-1][:-4]
                dept = tds[5].get_text(" ", strip=True) if len(tds) > 5 else ""
                items.append(_tn_item("Extraordinary", d, urljoin(TN_BASE, href), stem, a.get_text(" ", strip=True), dept))
        elif status not in (404, 410):
            failures += 1

    items.sort(key=lambda it: (it["issue_date"], str(it["series"]), str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Tamil Nadu] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} Part VI Section 4 file(s) skipped.")
    return unique, skipped_private, failures


def scrape_tamilnadu(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=TN_BASE + "archives.php")
    items, _priv, failures = tamilnadu_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Tamil Nadu", items, out_root, session)


# ---------------------------------------------------------------------------
# Madhya Pradesh (govtpress.mp.gov.in): CodeIgniter page with an AJAX table.
# ---------------------------------------------------------------------------
MP_BASE = "https://govtpress.mp.gov.in"
MP_PAGE_SIZE = 15
MP_TOTAL_REGEX = re.compile(r"Showing\s+\d+\s+to\s+\d+\s+of\s+(\d+)", re.IGNORECASE)
# cat_id values of the portal's category filter (verified live 03-12-2026): (label, part number or 0 for Extraordinary)
MP_CATEGORIES: List[Tuple[int, str, int]] = [
    (11, "Ordinary", 1),
    (12, "Ordinary", 2),
    (13, "Ordinary", 3),
    (14, "Ordinary", 4),
    (15, "Extraordinary", 0),
]


def _mp_page(session: requests.Session, year: int, cat_id: int, offset: int) -> Optional[Tuple[List[Dict[str, object]], int]]:
    """One page of one category for one year. Within a category the rows come ascending by date,
    15 to a page. None = request failed."""
    text, status = _http_text(
        session,
        f"{MP_BASE}/Gazette/ajaxPaginationData/{offset}",
        method="post",
        data={"page": str(offset), "sTitle": "", "ci_csrf_token": "", "cat_id": str(cat_id), "department_id": "", "year": str(year)},
        headers={"X-Requested-With": "XMLHttpRequest", "Referer": f"{MP_BASE}/gazette"},
    )
    if status != 200:
        return None
    tm = MP_TOTAL_REGEX.search(text)
    total = int(tm.group(1)) if tm else 0
    rows: List[Dict[str, object]] = []
    for tr in BeautifulSoup(text, "lxml").find_all("tr"):
        tds = tr.find_all("td", recursive=False)
        if len(tds) < 8:
            continue
        a = tds[-1].find("a", href=True)  # the commented-out duplicate link is not parsed as a tag
        d = extract_date_from_text(tds[3].get_text(" ", strip=True))
        if a is None or d is None or not a["href"].lower().split("?")[0].endswith(".pdf"):
            continue
        rows.append(
            {
                "date": d,
                "number": tds[2].get_text(strip=True),
                "dept": tds[5].get_text(" ", strip=True),
                "subject": tds[6].get_text(" ", strip=True),
                "url": sanitize_pdf_url(urljoin(MP_BASE + "/", a["href"].strip())),
            }
        )
    return rows, total


def mp_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. POST /Gazette/ajaxPaginationData/<offset> with page, sTitle, cat_id,
    department_id, year (and an empty ci_csrf_token) returns an HTML table, 15 rows a page, with
    'Showing 1 to 15 of N'. Unfiltered, the table runs all Ordinary rows by date and then all Extraordinary
    rows by date, so it is NOT one date order. Each category on its own (cat_id 11-14 = Ordinary Part 1-4,
    15 = Extraordinary) IS in date order, so each category is read separately, with a bisection on the page
    dates to reach the start of the range. The issue number comes from the table, not the file name: the
    portal's file names are unreliable (2025-08-22-34-part-11.pdf, 2025-11-27-Ex-3171.pdf, 80mb.pdf).
    Part 3 is the private part; default mode counts it and skips it, and keeps everything else.
    """
    if session is None:
        session = build_http_session(referer=MP_BASE + "/gazette")
    _http_text(session, f"{MP_BASE}/gazette")  # sets the session cookie the table endpoint expects
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    cache: Dict[Tuple[int, int, int], Optional[Tuple[List[Dict[str, object]], int]]] = {}

    def page(yr: int, cat: int, off: int) -> Optional[Tuple[List[Dict[str, object]], int]]:
        if (yr, cat, off) not in cache:
            cache[(yr, cat, off)] = _mp_page(session, yr, cat, off)  # type: ignore[arg-type]
        return cache[(yr, cat, off)]

    for yr in range(start_date.year, end_date.year + 1):
        for cat_id, series, part in MP_CATEGORIES:
            first = page(yr, cat_id, 0)
            if first is None:
                failures += 1
                continue
            rows0, total = first
            if not rows0 or total <= 0:
                continue
            last_page = (total - 1) // MP_PAGE_SIZE
            lo, hi = 0, last_page
            while lo < hi:  # first page whose last row is on or after the start date
                mid = (lo + hi) // 2
                pg = page(yr, cat_id, mid * MP_PAGE_SIZE)
                if pg is None:
                    failures += 1
                    lo = 0
                    break
                if pg[0] and pg[0][-1]["date"] < start_date:  # type: ignore[operator]
                    lo = mid + 1
                else:
                    hi = mid
            p = max(0, lo - 1)  # one page back: rows of one date can straddle a page boundary
            while p <= last_page:
                pg = page(yr, cat_id, p * MP_PAGE_SIZE)
                if pg is None:
                    failures += 1
                    break
                rows = pg[0]
                for r in rows:
                    d: dt.date = r["date"]  # type: ignore[assignment]
                    if not (start_date <= d <= end_date):
                        continue
                    if legislative_only and part == 3:
                        skipped_private += 1  # listed for the count only; never downloaded
                        continue
                    num_m = re.search(r"\d+", str(r["number"]))
                    n = int(num_m.group(0)) if num_m else 0
                    iso = d.isoformat()
                    if series == "Ordinary":
                        items.append(
                            {
                                "series": "Ordinary",
                                "issue_date": d,
                                "label": f"Part {part}",
                                "dept": f"Issue {n}",
                                "url": r["url"],
                                "fname": safe_filename(f"{iso}_Ordinary_No{n}_Part{part}"),
                                "key": f"{iso}-Ordinary-{n}-{part}",
                                "match": rf"{iso}[._](?:Ordinary_No0*{n}_Part{part}(?![0-9])|0*{n}\.Ordinary_Part-{part}(?![0-9]))",
                            }
                        )
                    else:
                        items.append(
                            {
                                "series": "Extraordinary",
                                "issue_date": d,
                                "label": str(r["subject"])[:80],
                                "dept": str(r["dept"])[:60],
                                "url": r["url"],
                                "fname": safe_filename(f"{iso}_Extraordinary_No{n}"),
                                "key": f"{iso}-Extraordinary-{n}",
                                "match": rf"{iso}[._](?:Extraordinary_No0*{n}|0*{n}\.Extraordinary)(?![0-9])",
                            }
                        )
                if rows and rows[-1]["date"] > end_date:  # type: ignore[operator]
                    break
                p += 1
                time.sleep(0.1)

    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Madhya Pradesh] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} Part 3 file(s) skipped.")
    return unique, skipped_private, failures


def scrape_madhyapradesh(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=MP_BASE + "/gazette")
    items, _priv, failures = mp_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Madhya Pradesh", items, out_root, session)


# ============================================================================
# Phase 2, Batch C: Karnataka, Andhra Pradesh, Bihar, Haryana
# ============================================================================

def _aspnet_fields(html_text: str) -> Tuple[str, List[Tuple[str, str]]]:
    """(form action, fields) of the first form on an ASP.NET page, as a browser would submit it without
    pressing any button: hidden and text inputs, the selected option of each select, checked radios and
    checkboxes. Submit, image and plain buttons are left out; the caller adds the one it presses."""
    soup = BeautifulSoup(html_text, "lxml")
    form = soup.find("form")
    if form is None:
        return "", []
    fields: List[Tuple[str, str]] = []
    for el in form.find_all(["input", "select", "textarea"]):
        name = el.get("name")
        if not name:
            continue
        if el.name == "select":
            opt = el.find("option", selected=True) or el.find("option")
            fields.append((name, opt.get("value", opt.get_text(strip=True)) if opt else ""))
            continue
        if el.name == "textarea":
            fields.append((name, el.get_text()))
            continue
        typ = (el.get("type") or "text").lower()
        if typ in ("submit", "image", "button", "reset", "file"):
            continue
        if typ in ("radio", "checkbox") and not el.has_attr("checked"):
            continue
        fields.append((name, el.get("value", "on" if typ in ("radio", "checkbox") else "")))
    return form.get("action", ""), fields


def _set_fields(fields: List[Tuple[str, str]], **updates: str) -> List[Tuple[str, str]]:
    """Copy of an ASP.NET field list with some names replaced or added (keys given with '$' as '__S__')."""
    upd = {k.replace("__S__", "$"): v for k, v in updates.items()}
    out = [(k, upd.pop(k) if k in upd else v) for k, v in fields]
    out.extend(upd.items())
    return out


# ---------------------------------------------------------------------------
# Karnataka (erajyapatra.karnataka.gov.in): ASP.NET, session id in the URL.
# ---------------------------------------------------------------------------
KARNATAKA_BASE = "https://erajyapatra.karnataka.gov.in/"
KA_P = "ctl00$ContentPlaceHolder1$"
# Part-wise search (EnhancedSearch.aspx): the radio list rblView picks the gazette kind; the part list follows it.
KARNATAKA_VIEWS: List[Tuple[str, int, str]] = [("Extra Ordinary", 0, "Extraordinary"), ("Weekly", 1, "Weekly"), ("Daily", 2, "Daily")]
KARNATAKA_SERIAL_REGEX = re.compile(r"WriteReadData/(\d{4})/(\d+)\.pdf", re.IGNORECASE)


def _ka_post(session: requests.Session, url: str, fields: List[Tuple[str, str]], referer: str) -> Tuple[str, str]:
    for attempt in range(1, 4):
        try:
            r = session.post(url, data=fields, headers={"Referer": referer}, timeout=90)
            if r.status_code == 200:
                return r.content.decode("utf-8", errors="replace"), r.url
        except Exception:
            pass
        time.sleep(1.5 * attempt)
    return "", url


def karnataka_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. The site keeps the session in the URL ((S(...))) and refuses its search pages
    without coming through the menu, so the flow is: home -> Searchmenu2.aspx -> 'part-wise search' button
    (imgbtn_week) -> EnhancedSearch.aspx. There the radio list rblView picks Extraordinary, Weekly or Daily
    (a postback that fills the Part list), then Part + month + year + Search gives one table (repeater rptmmain)
    with issue no, reference no, department, subject and date. Pressing a row's PDF button returns a page with
    window.open('../WriteReadData/<year>/<serial>.pdf'); that serial is the file's real name and is also the
    Internet Archive id (in.gazette.karnataka_erp.<date>.<serial>), so every listed row is resolved to it.
    The date search (Search1.aspx) is NOT used: it ignores the category and lists only part of each day.
    Default mode skips Part IV (private notices) and any subject matching the private-notice filter.
    Weekly issues have not been published in 2024-2026, so that view usually returns nothing.
    """
    if session is None:
        session = build_http_session(referer=KARNATAKA_BASE)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    try:
        home = session.get(KARNATAKA_BASE, timeout=60)
        base = home.url.rsplit("/", 1)[0] + "/"
        menu = session.get(base + "Searchmenu2.aspx", headers={"Referer": home.url}, timeout=60)
        action, fields = _aspnet_fields(menu.content.decode("utf-8", errors="replace"))
        page_html, page_url = _ka_post(
            session, urljoin(menu.url, action), fields + [(KA_P + "imgbtn_week", "x")], menu.url
        )
        if "rblView" not in page_html:
            raise RuntimeError("part-wise search page did not open")
    except Exception as e:
        print(f"  [Karnataka] could not open the search page: {e}")
        return [], 0, 1

    months: List[Tuple[int, int]] = []
    y, m = start_date.year, start_date.month
    while (y, m) <= (end_date.year, end_date.month):
        months.append((y, m))
        y, m = (y + 1, 1) if m == 12 else (y, m + 1)

    seen_serials: Set[str] = set()
    for view_value, view_idx, kind in KARNATAKA_VIEWS:
        action, fields = _aspnet_fields(page_html)
        view_html, view_url = _ka_post(
            session,
            urljoin(page_url, action),
            _set_fields(fields, **{"__EVENTTARGET": f"{KA_P}rblView${view_idx}", KA_P.replace("$", "__S__") + "rblView": view_value}),
            page_url,
        )
        if not view_html:
            failures += 1
            continue
        vsoup = BeautifulSoup(view_html, "lxml")
        psel = vsoup.find("select", attrs={"name": KA_P + "ddlministry"})
        parts = [(o.get("value", ""), o.get_text(strip=True)) for o in (psel.find_all("option") if psel else [])]
        parts = [(v, t) for v, t in parts if re.match(r"Part\b", t, re.IGNORECASE)]
        v_action, v_fields = _aspnet_fields(view_html)
        for part_value, part_text in parts:
            private_part = re.fullmatch(r"Part\s*IV", part_text.strip(), re.IGNORECASE) is not None
            for (yr, mo) in months:
                res_html, res_url = _ka_post(
                    session,
                    urljoin(view_url, v_action),
                    _set_fields(
                        v_fields,
                        **{
                            "__EVENTTARGET": "",
                            KA_P.replace("$", "__S__") + "rblView": view_value,
                            KA_P.replace("$", "__S__") + "ddlministry": part_value,
                            KA_P.replace("$", "__S__") + "rdbtnwise": "0",
                            KA_P.replace("$", "__S__") + "ddlmonth": str(mo),
                            KA_P.replace("$", "__S__") + "ddlyear": str(yr),
                            KA_P.replace("$", "__S__") + "Button1": "x",
                        },
                    ),
                    view_url,
                )
                if not res_html:
                    failures += 1
                    continue
                rsoup = BeautifulSoup(res_html, "lxml")
                buttons = rsoup.select('input[type="image"][name*="rptmmain"]')
                if not buttons:
                    continue
                r_action, r_fields = _aspnet_fields(res_html)
                for btn in buttons:
                    tr = btn.find_parent("tr")
                    if tr is None:
                        continue

                    def cell(suffix: str) -> str:
                        el = tr.find(id=re.compile(rf"rptmmain_{suffix}_\d+$"))
                        return el.get_text(" ", strip=True) if el else ""

                    d = extract_date_from_text(cell("lbl2"))
                    if not d or not (start_date <= d <= end_date):
                        continue
                    subject, dept, issue = cell("lbl_subject"), cell("lblmin"), cell("lblino")
                    if legislative_only and (private_part or not is_general_legislative_entry(subject)):
                        skipped_private += 1
                        continue
                    click_html, _ = _ka_post(
                        session,
                        urljoin(res_url, r_action),
                        _set_fields(r_fields, __EVENTTARGET="") + [(btn["name"] + ".x", "5"), (btn["name"] + ".y", "5")],
                        res_url,
                    )
                    sm = KARNATAKA_SERIAL_REGEX.search(click_html)
                    if not sm:
                        failures += 1
                        print(f"    [Karnataka] no file found for {kind} {part_text} issue {issue} of {d}")
                        continue
                    serial = sm.group(2)
                    if serial in seen_serials:
                        continue  # one gazette can be listed under more than one part
                    seen_serials.add(serial)
                    iso = d.isoformat()
                    part_slug = re.sub(r"\s+", "", part_text)
                    items.append(
                        {
                            "series": kind,
                            "issue_date": d,
                            "label": f"{part_text} | {subject}"[:80],
                            "dept": dept[:60],
                            "url": f"{KARNATAKA_BASE}WriteReadData/{sm.group(1)}/{serial}.pdf",
                            "fname": safe_filename(f"{iso}_{kind}_{part_slug}_No{re.sub(r'[^0-9A-Za-z]', '', issue) or 'x'}_{serial}"),
                            "key": f"{iso}-{serial}",
                            "match": rf"{iso}(?:_[A-Za-z]+_Part[A-Z]+_No[0-9A-Za-z]+_{serial}|\.{serial})(?![0-9])",
                        }
                    )
                    time.sleep(0.1)
                time.sleep(0.2)

    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Karnataka] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} Part IV / private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_karnataka(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=KARNATAKA_BASE)
    items, _priv, failures = karnataka_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Karnataka", items, out_root, session)


# ---------------------------------------------------------------------------
# Andhra Pradesh (apegazette.cgg.gov.in): Spring form with CSRF; search needs a department.
# ---------------------------------------------------------------------------
AP_BASE = "https://apegazette.cgg.gov.in/"
AP_PRIVATE_REGEX = re.compile(r"\bchange\s+(?:of|in)\s+(?:names?|surnames?|religion|gender|date\s+of\s+birth)\b", re.IGNORECASE)


def _ap_jwt_file(token: str) -> str:
    """The upload name inside the signed link token: .../gazettes/1763986542455.pdf -> 1763986542455."""
    try:
        payload = token.split(".")[1]
        payload += "=" * (-len(payload) % 4)
        sub = str(__import__("json").loads(base64.urlsafe_b64decode(payload)).get("sub", ""))
        m = re.search(r"/([^/]+)\.pdf$", sub, re.IGNORECASE)
        return m.group(1) if m else ""
    except Exception:
        return ""


def andhra_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
    workers: int = 4,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. searchAllGazette is a form (with a _csrf token tied to the session cookie) that
    posts to searchAllGazettes. It returns nothing unless a department is chosen, so the listing runs one search
    per department (188 of them) for the date range (fromdate/todate as DDMMYYYY; year and month are ignored).
    Result table #displaytable1: S.No | Type / Part | Department | Subject | Date (dd-mon-yyyy) | Gazette No |
    Issue No | Notification No | download button openDocument('<signed token>'). The PDF is
    uploadGazette_view?filePath=<token>. Default mode drops the CHANGE OF NAMES issues (Commissioner of Printing,
    Extraordinary Part II) and anything else the private-notice filter catches.
    """
    if session is None:
        session = build_http_session(referer=AP_BASE)
    try:
        r = session.get(AP_BASE + "searchAllGazette", timeout=60)
        soup = BeautifulSoup(r.content.decode("utf-8", errors="replace"), "lxml")
        form = soup.find("form", id="searchGazetteForm")
        csrf = form.find("input", attrs={"name": "_csrf"})["value"]  # type: ignore[index,union-attr]
        depts = [(o.get("value", ""), o.get_text(strip=True)) for o in form.find("select", id="departmentId").find_all("option")]  # type: ignore[union-attr]
        depts = [(v, t) for v, t in depts if v]
        cur = (form.find("input", attrs={"name": "hdnCurDate"}) or {}).get("value", "")  # type: ignore[union-attr]
    except Exception as e:
        print(f"  [Andhra Pradesh] could not open the search form: {e}")
        return [], 0, 1

    def search(dept: Tuple[str, str]) -> Tuple[Optional[List[Dict[str, object]]], int]:
        fields = [
            ("_csrf", csrf), ("mode", "unspecified"), ("hdnCurDate", cur), ("departmentId", dept[0]),
            ("gazeeteTypeId", ""), ("gazeetePartId", ""), ("year", ""), ("month1", ""),
            ("fromdate", start_date.strftime("%d%m%Y")), ("todate", end_date.strftime("%d%m%Y")),
            ("gazetteno", ""), ("abstract1", ""), ("_csrf", csrf),
        ]
        text, status = _http_text(session, AP_BASE + "searchAllGazettes", method="post", data=fields,  # type: ignore[arg-type]
                                  headers={"Referer": AP_BASE + "searchAllGazette"})
        if status != 200:
            return None, 0
        out: List[Dict[str, object]] = []
        priv = 0
        table = BeautifulSoup(text, "lxml").find("table", id="displaytable1")
        for tr in (table.find_all("tr") if table else []):
            tds = tr.find_all("td", recursive=False)
            if len(tds) < 9:
                continue
            m = re.search(r"openDocument\('([^']+)'\)", str(tds[8]))
            d = extract_date_from_text(tds[4].get_text(" ", strip=True))
            if not m or not d or not (start_date <= d <= end_date):
                continue
            kind_part = tds[1].get_text(" ", strip=True)
            subject = tds[3].get_text(" ", strip=True)
            if legislative_only and (AP_PRIVATE_REGEX.search(subject) or not is_general_legislative_entry(subject)):
                priv += 1
                continue
            kind = "Weekly" if kind_part.lower().startswith("weekly") else "Extraordinary"
            part = re.sub(r"[^0-9A-Za-z]+", "", kind_part.split("/", 1)[-1]) or "NA"
            gno = re.sub(r"\D", "", tds[5].get_text(strip=True)) or "0"
            issue = re.sub(r"\D", "", tds[6].get_text(strip=True)) or "0"
            fid = _ap_jwt_file(m.group(1)) or f"g{gno}"
            iso = d.isoformat()
            out.append(
                {
                    "series": kind,
                    "issue_date": d,
                    "label": f"{kind_part} | {subject}"[:80],
                    "dept": tds[2].get_text(" ", strip=True)[:60],
                    "url": AP_BASE + "uploadGazette_view?filePath=" + m.group(1),
                    "fname": safe_filename(f"{iso}_{kind}_{part}_No{gno}_{fid}"),
                    "key": f"{iso}-{fid}",
                    "match": rf"(?:{iso}_[A-Za-z]+_[0-9A-Za-z]+_No{gno}_{re.escape(fid)}(?![0-9])|andhra_new\.{iso}\.{re.escape(fid)}(?![0-9])|andhra_(?:extraordinary|weekly)\.{iso}\.(?:{gno}|{issue})(?![0-9]))",
                }
            )
        return out, priv

    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        for got, priv in pool.map(search, depts):
            if got is None:
                failures += 1
                continue
            items.extend(got)
            skipped_private += priv
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Andhra Pradesh] {len(unique)} file(s) listed for {start_date} -> {end_date} from {len(depts)} departments; "
          f"{skipped_private} change-of-name / private item(s) skipped; {failures} department search(es) failed.")
    return unique, skipped_private, failures


def scrape_andhra(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=AP_BASE + "searchAllGazette")
    items, _priv, failures = andhra_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Andhra Pradesh", items, out_root, session)


# ---------------------------------------------------------------------------
# NIC 'GazettePrinting' portals (Bihar, Jharkhand): SearchGazette.aspx, the PDF comes back from a postback.
# ---------------------------------------------------------------------------
BH_P = "ctl00$ContentPlaceHolder1$"
BIHAR_FILE_REGEX = re.compile(r"(\d+)_([12])_(\d{4})\.pdf", re.IGNORECASE)
# state key -> (SearchGazette.aspx URL, date format for the search boxes and the result rows, folder, press name)
NIC_GP_SITES: Dict[str, Tuple[str, str, str, str]] = {
    # Bihar shows and takes dates in US order (MM/DD/YYYY); verified 03-12-2026.
    "bihar": ("https://egazette.bihar.gov.in/GazettePrinting/SearchGazette.aspx", "%m/%d/%Y", "Bihar", "Bihar Secretariat Press"),
    # Jharkhand: same software, day first (dd/MM/yyyy); verified 03-12-2026.
    "jharkhand": ("https://egazette.jharkhand.gov.in/SearchGazette.aspx", "%d/%m/%Y", "Jharkhand", "Jharkhand Government Press"),
}
BIHAR_SEARCH = NIC_GP_SITES["bihar"][0]
BIHAR_BASE = BIHAR_SEARCH.rsplit("/", 1)[0] + "/"


def _bihar_rows(html_text: str, date_fmt: str = "%m/%d/%Y") -> Tuple[List[Dict[str, object]], List[str], str]:
    """(rows, page arguments seen in the pager, grid id) of one result page of SearchGazette.aspx."""
    soup = BeautifulSoup(html_text, "lxml")
    rows: List[Dict[str, object]] = []
    grid_target = ""
    for tr in soup.find_all("tr"):
        tds = tr.find_all("td", recursive=False)
        if len(tds) < 7:
            continue
        fm = BIHAR_FILE_REGEX.search(tds[-1].get_text(strip=True))
        a = tds[0].find("a", href=True)
        if not fm or a is None:
            continue
        tm = re.search(r"__doPostBack\('([^']+)'", a["href"])
        if not tm:
            continue
        try:
            d = dt.datetime.strptime(tds[1].get_text(strip=True), date_fmt).date()
        except ValueError:
            continue
        rows.append({"target": tm.group(1), "date": d, "number": fm.group(1), "type": fm.group(2),
                     "year": fm.group(3), "file": fm.group(0), "pages": f"{tds[3].get_text(strip=True)}-{tds[4].get_text(strip=True)}"})
    pages: List[str] = []
    for a in soup.find_all("a", href=True):
        pm = re.search(r"__doPostBack\('([^']+)','(Page\$\d+)'\)", a["href"])
        if pm:
            grid_target = pm.group(1)
            if pm.group(2) not in pages:
                pages.append(pm.group(2))
    return rows, pages, grid_target


def _bihar_walk(
    start_date: dt.date,
    end_date: dt.date,
    session: requests.Session,
    on_page,  # (page_html, rows) -> None, called once per result page
    site: str = "bihar",
) -> int:
    """Run the date search once per calendar year in the range and visit every result page. Returns failures."""
    search_url, date_fmt, _folder, _press = NIC_GP_SITES[site]
    failures = 0
    for yr in range(start_date.year, end_date.year + 1):
        lo, hi = max(start_date, dt.date(yr, 1, 1)), min(end_date, dt.date(yr, 12, 31))
        text, status = _http_text(session, search_url)
        if status != 200:
            failures += 1
            continue
        _a, fields = _aspnet_fields(text)
        fields = _set_fields(
            fields,
            **{
                BH_P.replace("$", "__S__") + "TYPE": "RadioButton1",
                BH_P.replace("$", "__S__") + "TextBox1": lo.strftime(date_fmt),
                BH_P.replace("$", "__S__") + "TextBox2": hi.strftime(date_fmt),
                BH_P.replace("$", "__S__") + "ddlYear": str(yr),
                BH_P.replace("$", "__S__") + "BtnSearch": "Search",
            },
        )
        page_html, status = _http_text(session, search_url, method="post", data=fields)  # type: ignore[arg-type]
        if status != 200:
            failures += 1
            continue
        visited = {"Page$1"}
        while True:
            rows, pages, grid = _bihar_rows(page_html, date_fmt)
            on_page(page_html, rows)
            nxt = next((p for p in pages if p not in visited and int(p.split("$")[1]) > max(int(v.split("$")[1]) for v in visited)), None)
            if not nxt or not grid:
                break
            visited.add(nxt)
            _a, pf = _aspnet_fields(page_html)
            page_html, status = _http_text(
                session, search_url, method="post", data=_set_fields(pf, __EVENTTARGET=grid, __EVENTARGUMENT=nxt)  # type: ignore[arg-type]
            )
            if status != 200:
                failures += 1
                break
            time.sleep(0.2)
    return failures


def _bihar_item(r: Dict[str, object], site: str = "bihar") -> Dict[str, object]:
    search_url, _fmt, _folder, press = NIC_GP_SITES[site]
    d: dt.date = r["date"]  # type: ignore[assignment]
    kind = "Ordinary" if r["type"] == "1" else "Extraordinary"
    iso, n = d.isoformat(), str(r["number"])
    return {
        "series": kind,
        "issue_date": d,
        "label": f"{kind} No. {n} (pages {r['pages']})",
        "dept": press,
        "url": search_url,  # no direct file URL: the PDF is returned by a postback from the result page
        "fname": safe_filename(f"{iso}_{kind}_No{n}"),
        "key": f"{iso}-{kind}-{n}",
        "match": rf"{iso}[._](?:(?:Ordinary|Extraordinary)_No)?{n}(?![0-9])",
    }


# Sites that send an incomplete certificate chain (Python cannot verify them without the OS trust store).
NIC_GP_OS_TRUST: Set[str] = {"jharkhand"}


def _nic_gp_listing(site: str, start_date: dt.date, end_date: dt.date, session: Optional[requests.Session]) -> Tuple[List[Dict[str, object]], int, int]:
    if session is None:
        session = build_http_session(referer=NIC_GP_SITES[site][0])
    if site in NIC_GP_OS_TRUST:
        _mount_os_trust(session, NIC_GP_SITES[site][0].rsplit("/", 1)[0] + "/")
    items: List[Dict[str, object]] = []

    def collect(_html: str, rows: List[Dict[str, object]]) -> None:
        for r in rows:
            if start_date <= r["date"] <= end_date:  # type: ignore[operator]
                items.append(_bihar_item(r, site))

    failures = _bihar_walk(start_date, end_date, session, collect, site)
    by_key: Dict[str, Dict[str, object]] = {}
    for it in sorted(items, key=lambda it: (it["issue_date"], str(it["fname"]))):  # type: ignore[arg-type,return-value]
        by_key.setdefault(str(it["key"]), it)  # every row shares the search page as its URL, so dedupe by key
    unique = list(by_key.values())
    print(f"\n  [{NIC_GP_SITES[site][2]}] {len(unique)} gazette(s) listed for {start_date} -> {end_date}; weekly issues are combined PDFs, so nothing is split off.")
    return unique, 0, failures


def bihar_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. SearchGazette.aspx: type All, 'Published Date between' as MM/DD/YYYY, year,
    Search -> '<N> Gazettes Found', 15 rows a page (pager Page$N postbacks). Each row: gazette number (a postback
    link that returns the PDF itself), date, type, first and last page, year, and the file name
    <number>_<1 Ordinary | 2 Extraordinary>_<year>.pdf. The weekly Ordinary gazette is ONE combined PDF that
    mixes government notifications with private name-change notices, so it is kept in default mode too.
    """
    return _nic_gp_listing("bihar", start_date, end_date, session)


def jharkhand_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """Verified live 03-12-2026: the same NIC software as Bihar at egazette.jharkhand.gov.in, with dates as
    dd/MM/yyyy (8 gazettes for 16-25 Nov 2025). The weekly Ordinary gazette is one combined PDF; it is kept."""
    return _nic_gp_listing("jharkhand", start_date, end_date, session)


def _nic_gp_scrape(site: str, start_date: dt.date, end_date: dt.date, out_root: Path) -> List[Dict[str, str]]:
    search_url, _fmt, folder, _press = NIC_GP_SITES[site]
    session = build_http_session(referer=search_url)
    if site in NIC_GP_OS_TRUST:
        _mount_os_trust(session, search_url.rsplit("/", 1)[0] + "/")
    rows_out: List[Dict[str, str]] = []
    seen: Set[str] = set()
    counts = {"fail": 0}

    def fetch_page(page_html: str, rows: List[Dict[str, object]]) -> None:
        _a, pf = _aspnet_fields(page_html)
        for r in rows:
            if not (start_date <= r["date"] <= end_date):  # type: ignore[operator]
                continue
            it = _bihar_item(r, site)
            out_dir = out_root / folder / str(it["issue_date"].year)  # type: ignore[union-attr]
            out_dir.mkdir(parents=True, exist_ok=True)
            dest = out_dir / str(it["fname"])
            if str(it["key"]) in seen or (dest.exists() and dest.stat().st_size > 1024):
                continue
            seen.add(str(it["key"]))
            data = b""
            for attempt in range(1, 4):
                try:
                    pr = session.post(search_url, data=_set_fields(pf, __EVENTTARGET=str(r["target"]), __EVENTARGUMENT=""), timeout=180)
                    data = pr.content.lstrip()
                    if pr.status_code == 200 and data.startswith(b"%PDF-"):
                        break
                except Exception:
                    pass
                time.sleep(2 * attempt)
            if not (data.startswith(b"%PDF-") and len(data) > 1024):
                print(f"    [FAIL] {it['fname']}: no PDF came back")
                counts["fail"] += 1
                note_failure()
                continue
            dest.write_bytes(data)
            print(f"    [OK  ] {it['fname']} ({len(data) // 1024} KB)")
            rows_out.append(
                {
                    "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                    "state": folder,
                    "notification_date": str(it["issue_date"]),
                    "year": str(it["issue_date"].year),  # type: ignore[union-attr]
                    "category_or_part": f"{it['series']} | {it['label']}"[:120],
                    "filename": str(it["fname"]),
                    "status": "ok",
                    "source_url": f"{search_url} (postback, file {r['file']})",
                    "saved_path": str(dest),
                }
            )
            time.sleep(0.3)

    failures = _bihar_walk(start_date, end_date, session, fetch_page, site)
    for _ in range(failures):
        note_failure()
    print(f"\n  [{folder}] {len(rows_out)} gazette(s) downloaded; {counts['fail']} failed.")
    return rows_out


def scrape_bihar(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    return _nic_gp_scrape("bihar", start_date, end_date, out_root)


def scrape_jharkhand(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    return _nic_gp_scrape("jharkhand", start_date, end_date, out_root)


# ---------------------------------------------------------------------------
# Haryana: the portal (egazetteharyana.gov.in) fails TLS (certificate for another host), so Internet
# Archive is the route. Each IA item is one notification with Department and Subject in its description.
# ---------------------------------------------------------------------------
HARYANA_PORTAL = "https://www.egazetteharyana.gov.in/home.aspx"


def scrape_haryana(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    """Checked 03-12-2026: www.egazetteharyana.gov.in redirects to egazetteharyana.gov.in, whose TLS certificate is
    issued for a different name, so a correct HTTPS client refuses it. Certificate checks are NOT switched off.
    This adapter therefore only reports; the platform uses Internet Archive first for Haryana."""
    try:
        requests.get(HARYANA_PORTAL, timeout=30, headers={"User-Agent": USER_AGENT})
        print("  [Haryana] the portal answered over valid HTTPS; a portal adapter can now be written. Using Internet Archive for now.")
    except requests.exceptions.SSLError:
        print("  [Haryana] portal TLS certificate still invalid for its host name; Internet Archive is the only route.")
    except Exception as e:
        print(f"  [Haryana] portal not reachable ({type(e).__name__}); Internet Archive is the only route.")
    return []


def _ia_subject(desc_plain: str) -> str:
    m = re.search(r"Subject:\s*(.+?)\s*(?:Notification Number:|Notification No|Part Number:|Gazette Source:|District:|$)", desc_plain)
    return m.group(1).strip() if m else ""


# Default-mode check on the Subject inside an IA description (titles of these states carry no subject).
IA_DESC_PRIVATE_REGEX: Dict[str, "re.Pattern[str]"] = {
    "haryana": re.compile(r"\bchange\s+(?:of|in)\s+(?:names?|surnames?|religion|gender|date\s+of\s+birth)\b|\bname\s+change\b", re.IGNORECASE),
    "andhrapradesh": AP_PRIVATE_REGEX,
    "central": re.compile(r"\bchange\s+(?:of|in)\s+(?:names?|surnames?|religion|gender|sex|date\s+of\s+birth)\b|\bname\s+change\b", re.IGNORECASE),
}


def ia_desc_is_private(state_key: str, desc_plain: str) -> bool:
    rx = IA_DESC_PRIVATE_REGEX.get(state_key)
    if rx is None:
        return False
    subject = _ia_subject(desc_plain)
    return bool(rx.search(subject)) or not is_general_legislative_entry(subject)


def haryana_number_gaps(docs: List[Dict[str, str]]) -> None:
    """Numbering check for Haryana, used in place of a portal count (the portal cannot be reached):
    Extraordinary gazettes are numbered N-YYYY/Ext and weekly Ordinary ones N-YYYY. Any number missing
    between the lowest and highest seen in the range is printed."""
    seqs: Dict[Tuple[str, str], Set[int]] = {}
    for doc in docs:
        desc = re.sub(r"<[^>]+>", " ", str(doc.get("description", "")))
        m = re.search(r"Gazette Number:\s*(\d+)-(\d{4})(/Ext)?", desc)
        if m:
            seqs.setdefault(("Extraordinary" if m.group(3) else "Ordinary", m.group(2)), set()).add(int(m.group(1)))
    for (kind, yr), nums in sorted(seqs.items()):
        missing = sorted(set(range(min(nums), max(nums) + 1)) - nums)
        for n in missing:
            note_missing(f"{kind} No. {n} ({yr})",
                         "Gazette number missing from the sequence on Internet Archive; the official site could not be checked")
        print(f"  [IA CHECK] Haryana {kind} {yr}: gazette numbers {min(nums)}-{max(nums)} present"
              + (f"; MISSING in Internet Archive: {', '.join(map(str, missing[:30]))}" if missing else "; no gaps."))


# ============================================================================
# Phase 2, Batch D (part 1): Telangana, Manipur, Mizoram, Delhi
# ============================================================================

# ---------------------------------------------------------------------------
# Telangana (tggazette.cgg.gov.in): one static page lists every gazette of a type.
# ---------------------------------------------------------------------------
TG_BASE = "https://tggazette.cgg.gov.in/"
TG_PRIVATE_REGEX = re.compile(r"\bchange\s+(?:of|in)\s+(?:names?|surnames?|religion|gender|date\s+of\s+birth)\b", re.IGNORECASE)


def telangana_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. homeAllGazetteSearch?type=1 (Extraordinary, about 12 MB, every gazette since 2014)
    and type=2 (Weekly, 3 old rows) are full tables #gazettesTable: S.No | Type / Part | Department / Issued By |
    Abstract | Date (dd-Mon-yyyy) | Gazette No | Job No | link viewDocument/<id>. The search form ignores its date
    fields, so the full table is read once and filtered here. The viewDocument id is also the Internet Archive id
    (in.gazette.telangana.<date>.<id>). Default mode drops Part II 'Change of Name' issues (Commissioner of Printing).
    """
    if session is None:
        session = build_http_session(referer=TG_BASE)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    for type_no, kind in ((1, "Extraordinary"), (2, "Weekly")):
        text, status = _http_text(session, f"{TG_BASE}homeAllGazetteSearch?type={type_no}", timeout=300)
        if status != 200:
            failures += 1
            continue
        table = BeautifulSoup(text, "lxml").find("table", id="gazettesTable")
        for tr in (table.find_all("tr") if table else []):
            tds = tr.find_all("td", recursive=False)
            if len(tds) < 8:
                continue
            a = tds[7].find("a", href=True)
            d = extract_date_from_text(tds[4].get_text(" ", strip=True))
            if a is None or d is None or not (start_date <= d <= end_date):
                continue
            m = re.search(r"viewDocument/(\d+)", a["href"])
            if not m:
                continue
            doc_id = m.group(1)
            kind_part = tds[1].get_text(" ", strip=True)
            dept = tds[2].get_text(" ", strip=True)
            subject = tds[3].get_text(" ", strip=True)
            if legislative_only and (
                re.search(r"\bchange\s+of\s+name", dept, re.IGNORECASE) or TG_PRIVATE_REGEX.search(subject) or not is_general_legislative_entry(subject)
            ):
                skipped_private += 1
                continue
            part = re.sub(r"[^0-9A-Za-z]+", "", kind_part.split("/", 1)[-1]) or "NA"
            gno = re.sub(r"\D", "", tds[5].get_text(strip=True)) or "0"
            iso = d.isoformat()
            items.append(
                {
                    "series": kind,
                    "issue_date": d,
                    "label": f"{kind_part} | {subject}"[:80],
                    "dept": dept[:60],
                    "url": f"{TG_BASE}viewDocument/{doc_id}",
                    "fname": safe_filename(f"{iso}_{kind}_{part}_No{gno}_{doc_id}"),
                    "key": f"{iso}-{doc_id}",
                    "match": rf"(?:_No{gno}_{doc_id}|telangana\.{iso}\.{doc_id})(?![0-9])",
                }
            )
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Telangana] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} change-of-name / private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_telangana(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=TG_BASE)
    items, _priv, failures = telangana_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Telangana", items, out_root, session)


# ---------------------------------------------------------------------------
# Manipur (egazettemanipur.mn.gov.in): portal in use since August 2025.
# ---------------------------------------------------------------------------
MANIPUR_BASE = "https://egazettemanipur.mn.gov.in/"
MANIPUR_OPTION_REGEX = re.compile(r"\[(\d{2}/\d{2}/\d{4})\]\s*((\d+)/(EG|WG)/[^\s]+)")


def manipur_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. The search pages carry a CAPTCHA, which this adapter does NOT touch. It does not need
    to: the 'Gazette Number' dropdown on searchG.aspx lists every gazette on the portal, e.g.
    '[03/12/2026] 304/EG/2026-27/03-12-2026' (EG = Extraordinary, WG = Weekly), and each PDF opens at
    OPENFILE1.aspx?ID=<that id>&etype=SPECIAL. The portal starts on 01-08-2025; earlier years are on
    manipurgovtpress.nic.in and egazette.mn.gov.in and come from Internet Archive here. The weekly gazette is one
    combined PDF (Parts I to IX, Part IX holding registrations and notices), so nothing is split off.
    """
    if session is None:
        session = build_http_session(referer=MANIPUR_BASE)
    text, status = _http_text(session, MANIPUR_BASE + "searchG.aspx")
    if status != 200:
        return [], 0, 1
    sel = BeautifulSoup(text, "lxml").find("select", attrs={"name": re.compile(r"DDlistGazette$")})
    items: List[Dict[str, object]] = []
    for opt in (sel.find_all("option") if sel else []):
        m = MANIPUR_OPTION_REGEX.search(opt.get("value", "") + " " + opt.get_text(" ", strip=True))
        if not m:
            continue
        try:
            d = dt.datetime.strptime(m.group(1), "%d/%m/%Y").date()
        except ValueError:
            continue
        if not (start_date <= d <= end_date):
            continue
        gid, num, kind = m.group(2), m.group(3), m.group(4)
        iso = d.isoformat()
        series = "Extraordinary" if kind == "EG" else "Weekly"
        items.append(
            {
                "series": series,
                "issue_date": d,
                "label": gid,
                "dept": "Directorate of Printing & Stationery, Manipur",
                "url": f"{MANIPUR_BASE}OPENFILE1.aspx?ID={quote(gid)}&etype=SPECIAL",
                "fname": safe_filename(f"{iso}_Manipur_{kind}_No{num}"),
                "key": f"{iso}-{kind}-{num}",
                "match": rf"{iso}(?:_Manipur_{kind}_No{num}(?![0-9])|\.{num}_{kind.lower()}_" + (rf"|\.{num}\.pdf)" if kind == "EG" else ")"),
            }
        )
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Manipur] {len(unique)} gazette(s) listed for {start_date} -> {end_date} (portal holds 01-08-2025 onwards).")
    return unique, 0, 0


def scrape_manipur(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=MANIPUR_BASE + "searchG.aspx")
    items, _priv, failures = manipur_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Manipur", items, out_root, session)


# ---------------------------------------------------------------------------
# Mizoram (egazette.mizoram.gov.in): JSON API behind a single-page app.
# ---------------------------------------------------------------------------
MIZORAM_BASE = "https://egazette.mizoram.gov.in/"
MIZORAM_PRIVATE_CATEGORIES = {"deed of change of name"}


def mizoram_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. GET /api/gazettes?page=N&per_page=100&status=published&month=M&year=Y&... returns
    Laravel pagination {gazettes: {data, last_page, total}}; pages start at 1 (page 0 repeats page 1). Each item has
    issue_date, issue_no, type (extraordinary / ordinary), category.name, departments, subject and media.path
    (storage/gazette/<file>.pdf). Default mode drops the category 'Deed Of Change of Name'.
    """
    if session is None:
        session = build_http_session(referer=MIZORAM_BASE)
    import json as _json
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    y, mo = start_date.year, start_date.month
    while (y, mo) <= (end_date.year, end_date.month):
        page, last = 1, 1
        while page <= last:
            text, status = _http_text(
                session,
                f"{MIZORAM_BASE}api/gazettes?page={page}&per_page=100&subject=&status=published&category_id=&department_id=&type=&month={mo}&year={y}&raw_text=",
                headers={"Accept": "application/json"},
            )
            if status != 200:
                failures += 1
                break
            try:
                g = _json.loads(text).get("gazettes", {})
            except ValueError:
                failures += 1
                break
            last = int(g.get("last_page") or 1)
            for it in g.get("data", []):
                d = extract_date_from_text(str(it.get("issue_date", "")))
                path = str((it.get("media") or {}).get("path") or it.get("file") or "")
                if not d or not path or not (start_date <= d <= end_date):
                    continue
                category = str((it.get("category") or {}).get("name", ""))
                subject = str(it.get("subject", ""))
                if legislative_only and (category.strip().lower() in MIZORAM_PRIVATE_CATEGORIES or not is_general_legislative_entry(subject)):
                    skipped_private += 1
                    continue
                kind = str(it.get("type", "")).capitalize() or "Gazette"
                no = re.sub(r"[^0-9A-Za-z]", "", str(it.get("issue_no", ""))) or "x"
                gid = str(it.get("id", ""))
                iso = d.isoformat()
                items.append(
                    {
                        "series": kind,
                        "issue_date": d,
                        "label": f"{category} | {subject}"[:80],
                        "dept": ", ".join(str(x.get("name", "")) for x in (it.get("departments") or []))[:60],
                        "url": MIZORAM_BASE + path.lstrip("/"),
                        "fname": safe_filename(f"{iso}_Mizoram_{kind}_No{no}_{gid}"),
                        "key": f"{iso}-{gid}",
                        "match": rf"(?:_Mizoram_{kind}_No{no}_{gid}(?![0-9])|mizoram\.{iso}\.{kind.lower()}-issue-{no}-)",
                    }
                )
            page += 1
            time.sleep(0.2)
        y, mo = (y + 1, 1) if mo == 12 else (y, mo + 1)
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Mizoram] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} 'Deed Of Change of Name' / private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_mizoram(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=MIZORAM_BASE)
    items, _priv, failures = mizoram_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Mizoram", items, out_root, session)


# ---------------------------------------------------------------------------
# Delhi: published on the central eGazette (egazette.gov.in), NIC software as for Ladakh.
# ---------------------------------------------------------------------------
DELHI_BASE = "https://egazette.gov.in/"
DELHI_ID_REGEX = re.compile(r"SG-DL-([EW])-(\d{2})(\d{2})(\d{4})-(\d+)")


def _mount_os_trust(session: requests.Session, prefix: str) -> bool:
    """Verify `prefix` with the operating system's certificate checker instead of Python's bundle.
    egazette.gov.in sends an incomplete certificate chain: browsers and macOS fetch the missing intermediate
    certificate themselves, Python's ssl module does not, and fails with 'unable to get local issuer certificate'.
    The `truststore` package (pip3 install truststore) hands verification to the OS. This is still full
    verification; nothing is switched off. Returns False when truststore is not installed."""
    try:
        import truststore  # type: ignore[import-not-found]
    except ImportError:
        print(f"  [TLS] {prefix} sends an incomplete certificate chain. Install the 'truststore' package "
              "(pip3 install truststore) so Python can verify it the way your browser does.")
        return False
    ctx = truststore.SSLContext(ssl.PROTOCOL_TLS_CLIENT)

    class _OSTrustAdapter(HTTPAdapter):
        def init_poolmanager(self, *args, **kwargs):
            kwargs["ssl_context"] = ctx
            super().init_poolmanager(*args, **kwargs)

    session.mount(prefix, _OSTrustAdapter(max_retries=Retry(total=3, backoff_factor=0.5, status_forcelist=[429, 500, 502, 503, 504], allowed_methods=["GET", "POST"])))
    return True


def _delhi_open_search(session: requests.Session) -> Tuple[str, str]:
    """home -> StateGazette.aspx -> DelhiGazette.aspx -> 'e-Published Gazettes' -> SearchCategory.aspx (Delhi).
    Each page refuses a visit that does not come from the one before it."""
    home = session.get(DELHI_BASE, timeout=60)
    state = session.get(DELHI_BASE + "StateGazette.aspx", headers={"Referer": home.url}, timeout=60)
    dg = session.get(DELHI_BASE + "DelhiGazette.aspx", headers={"Referer": state.url}, timeout=60)
    _a, fields = _aspnet_fields(dg.content.decode("utf-8", errors="replace"))
    btn = BeautifulSoup(dg.content, "lxml").find("input", attrs={"name": "After_ePublish"})
    session.post(DELHI_BASE + "DelhiGazette.aspx", data=fields + [("After_ePublish", btn.get("value", "") if btn else "")],
                 headers={"Referer": dg.url}, timeout=60)
    sc = session.get(DELHI_BASE + "SearchCategory.aspx", headers={"Referer": DELHI_BASE + "DelhiGazette.aspx"}, timeout=60)
    return sc.content.decode("utf-8", errors="replace"), sc.url


def delhi_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. SearchCategory.aspx in the Delhi context: Gazette Category (Extra Ordinary / Weekly,
    a postback), dates of issue From/To as dd-MMM-yyyy, image button ImgSubmitDetails_Delhi. Result grid
    gvGazetteList (15 rows a page, pager Page$N): department, subject, Part & Section, issue date, publish date,
    Gazette ID SG-DL-<E|W>-<ddmmyyyy of publishing>-<serial>. The PDF is /WriteReadData/<publish year>/<serial>.pdf,
    the same file Internet Archive stores as in.gazette.delhi.<e|w>.<date>.<serial>. Delhi's own gazette carries
    no separate private part (name changes go to the Gazette of India), so only the subject filter applies.
    """
    if session is None:
        session = build_http_session(referer=DELHI_BASE)
    _mount_os_trust(session, DELHI_BASE)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    try:
        page_html, page_url = _delhi_open_search(session)
        if "ddlGazetteCategory" not in page_html:
            raise RuntimeError("Delhi category search did not open")
    except Exception as e:
        print(f"  [Delhi] could not open the search page: {e}")
        return [], 0, 1
    target = DELHI_BASE + "SearchCategory.aspx"
    for category, kind in (("Extra Ordinary", "Extraordinary"), ("Weekly", "Weekly")):
        _a, fields = _aspnet_fields(page_html)
        cat_html, _s = _http_text(session, target, method="post",
                                  data=_set_fields(fields, __EVENTTARGET="ddlGazetteCategory", ddlGazetteCategory=category),  # type: ignore[arg-type]
                                  headers={"Referer": page_url})
        if not cat_html:
            failures += 1
            continue
        _a, fields = _aspnet_fields(cat_html)
        res_html, _s = _http_text(
            session, target, method="post",
            data=_set_fields(fields, __EVENTTARGET="", txtDateFrom=start_date.strftime("%d-%b-%Y"), txtDateTo=end_date.strftime("%d-%b-%Y"))  # type: ignore[arg-type]
            + [("ImgSubmitDetails_Delhi.x", "5"), ("ImgSubmitDetails_Delhi.y", "5")],
            headers={"Referer": page_url},
        )
        if not res_html:
            failures += 1
            continue
        visited = {1}
        while True:
            soup = BeautifulSoup(res_html, "lxml")
            grid = soup.find("table", id="gvGazetteList")
            for tr in (grid.find_all("tr") if grid else []):
                def lbl(key: str) -> str:
                    el = tr.find(id=re.compile(rf"gvGazetteList_{key}_\d+$"))
                    return el.get_text(" ", strip=True) if el else ""
                gm = DELHI_ID_REGEX.search(lbl("lbl_UGID"))
                d = extract_date_from_text(lbl("lbl_IssueDate"))
                if not gm or not d or not (start_date <= d <= end_date):
                    continue
                subject = lbl("lbl_Subject")
                if legislative_only and not is_general_legislative_entry(subject):
                    skipped_private += 1
                    continue
                serial, pub_year = gm.group(5), gm.group(4)
                part = re.sub(r"[^0-9A-Za-z]+", "", lbl("lbl_PartSection")) or "NA"
                iso = d.isoformat()
                alt_years = [str(y) for y in (d.year, int(pub_year) - 1, int(pub_year) + 1) if str(y) != pub_year]
                items.append(
                    {
                        "series": kind,
                        "issue_date": d,
                        "label": f"{lbl('lbl_PartSection')} | {subject}"[:80],
                        "dept": lbl("lbl_Department")[:60],
                        "url": f"{DELHI_BASE}WriteReadData/{pub_year}/{serial}.pdf",
                        "alt_urls": [f"{DELHI_BASE}WriteReadData/{y}/{serial}.pdf" for y in dict.fromkeys(alt_years)],
                        "fname": safe_filename(f"{iso}_Delhi_{kind}_{part}_{serial}"),
                        "key": f"{iso}-{serial}",
                        "match": rf"(?:_Delhi_[A-Za-z]+_[0-9A-Za-z]+_{serial}|delhi\.[ew]\.\d{{4}}-\d\d-\d\d\.{serial})(?![0-9])",
                    }
                )
            pages = sorted({int(x) for tup in re.findall(r"__doPostBack\(&#39;gvGazetteList&#39;,&#39;Page\$(\d+)|__doPostBack\('gvGazetteList','Page\$(\d+)", res_html) for x in tup if x})
            nxt = next((p for p in pages if p not in visited and p > max(visited)), None)
            if nxt is None:
                break
            visited.add(nxt)
            _a, pf = _aspnet_fields(res_html)
            res_html, _s = _http_text(session, target, method="post",
                                      data=_set_fields(pf, __EVENTTARGET="gvGazetteList", __EVENTARGUMENT=f"Page${nxt}"),  # type: ignore[arg-type]
                                      headers={"Referer": page_url})
            if not res_html:
                failures += 1
                break
            time.sleep(0.2)
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Delhi] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_delhi(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=DELHI_BASE)
    items, _priv, failures = delhi_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Delhi", items, out_root, session)


IA_DESC_PRIVATE_REGEX["telangana"] = TG_PRIVATE_REGEX


# ---------------------------------------------------------------------------
# Gazette of India (egazette.gov.in): the central gazette. Same NIC software and the same
# SearchCategory.aspx page as Delhi, entered from the main Search menu instead of the Delhi page.
# ---------------------------------------------------------------------------
CENTRAL_BASE = DELHI_BASE
CENTRAL_FOLDER = "Gazette of India"
CENTRAL_ID_REGEX = re.compile(r"CG-([A-Z]{2})-([EW])-(\d{2})(\d{2})(\d{4})-(\d+)")
# Part IV of the weekly gazette is advertisements and notices by private individuals and bodies:
# almost all of it is change of name, religion or gender.
CENTRAL_PRIVATE_PART_REGEX = re.compile(r"Part\s*[-:]?\s*IV\b", re.IGNORECASE)
CENTRAL_SEARCHMENU_SKIP = {"btnGazetteID", "btnContentID", "btnMinistry", "btnBill", "btnNotification",
                           "btnPublish", "btneSearch", "btnStandard", "btn_Reforms", "btnHindi"}


def _central_open_search(session: requests.Session) -> Tuple[str, str]:
    """home -> 'Search Gazette' (postback sgzt) -> SearchMenu.aspx -> category search -> SearchCategory.aspx.
    Steps follow the Indian Kanoon egazette scraper (srcs/central.py), which feeds Internet Archive daily."""
    home = session.get(CENTRAL_BASE, timeout=60)
    home_html = home.content.decode("utf-8", errors="replace")
    menu_url = urljoin(home.url, "SearchMenu.aspx")
    menu = session.get(menu_url, headers={"Referer": home.url}, timeout=60)
    menu_html = menu.content.decode("utf-8", errors="replace")
    if "SearchMenu" not in menu.url or "<form" not in menu_html:
        _a, fields = _aspnet_fields(home_html)
        fields = _set_fields(fields, __EVENTTARGET="sgzt", ddlkeyword="Select Keyword")  # type: ignore[arg-type]
        menu = session.post(home.url, data=fields, headers={"Referer": home.url}, timeout=60)
        menu_html = menu.content.decode("utf-8", errors="replace")
    _a, fields = _aspnet_fields(menu_html)
    form = BeautifulSoup(menu_html, "lxml").find("form")
    buttons = [b for b in (form.find_all("input", attrs={"type": "submit"}) if form else [])
               if b.get("name") and b["name"] not in CENTRAL_SEARCHMENU_SKIP]
    cat_btn = next((b for b in buttons if re.search(r"categor|type", (b.get("name", "") + b.get("value", "")), re.I)),
                   buttons[0] if buttons else None)
    if cat_btn is None:
        raise RuntimeError("no category-search button on SearchMenu.aspx")
    sc = session.post(menu.url, data=fields + [(cat_btn["name"], cat_btn.get("value", ""))],
                      headers={"Referer": menu.url}, timeout=60)
    sc_html = sc.content.decode("utf-8", errors="replace")
    if "ddlGazetteCategory" not in sc_html:
        sc = session.get(urljoin(menu.url, "SearchCategory.aspx"), headers={"Referer": menu.url}, timeout=60)
        sc_html = sc.content.decode("utf-8", errors="replace")
    return sc_html, sc.url


def central_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Gazette of India, Extraordinary and Weekly, from egazette.gov.in. SearchCategory.aspx: Gazette Category
    (a postback), dates From/To as dd-MMM-yyyy, image button ImgSubmitDetails; result grid gvGazetteList, 15 rows
    a page (pager Page$N) with ministry, department, subject, Part & Section, issue date and the Gazette ID
    CG-DL-<E|W>-<ddmmyyyy of publishing>-<serial>. The PDF is /WriteReadData/<publish year>/<serial>.pdf, the same
    file Internet Archive keeps as in.gazette.central.<e|w>.<date>.<serial>. The gazette is large (dozens of
    Extraordinary notifications a day), so each search covers one day.
    Default mode drops Part IV (private notices: change of name, religion, gender) and private subjects.
    """
    if session is None:
        session = build_http_session(referer=CENTRAL_BASE)
    _mount_os_trust(session, CENTRAL_BASE)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    try:
        page_html, page_url = _central_open_search(session)
        if "ddlGazetteCategory" not in page_html:
            title = BeautifulSoup(page_html, "lxml").title
            raise RuntimeError(f"category search did not open (page: {title.get_text(strip=True) if title else page_url})")
    except Exception as e:
        print(f"  [Gazette of India] could not open the search page: {e}")
        return [], 0, 1
    target = urljoin(page_url, "SearchCategory.aspx")
    soup0 = BeautifulSoup(page_html, "lxml")
    imgs = [i.get("name", "") for i in soup0.find_all("input", attrs={"type": "image"})]
    submit = "ImgSubmitDetails" if "ImgSubmitDetails" in imgs else next((n for n in imgs if n.startswith("ImgSubmitDetails")), "ImgSubmitDetails")
    sel = soup0.find("select", attrs={"name": "ddlGazetteCategory"})
    options = [(o.get("value", o.get_text(strip=True)), o.get_text(" ", strip=True)) for o in (sel.find_all("option") if sel else [])]

    def opt(pattern: str, fallback: str) -> str:
        return next((v for v, t in options if re.search(pattern, t, re.I)), fallback)

    cats = (("Extraordinary", opt(r"extra", "Extra Ordinary")), ("Weekly", opt(r"weekly", "Weekly")))
    day = start_date
    while day <= end_date:
        stamp = day.strftime("%d-%b-%Y")
        for cat_label, category in cats:
            _a, fields = _aspnet_fields(page_html)
            cat_html, _s = _http_text(session, target, method="post",
                                      data=_set_fields(fields, __EVENTTARGET="ddlGazetteCategory", ddlGazetteCategory=category),  # type: ignore[arg-type]
                                      headers={"Referer": target})
            if not cat_html:
                failures += 1
                continue
            _a, fields = _aspnet_fields(cat_html)
            res_html, _s = _http_text(
                session, target, method="post",
                data=_set_fields(fields, __EVENTTARGET="", ddlGazetteCategory=category, txtDateFrom=stamp, txtDateTo=stamp)  # type: ignore[arg-type]
                + [(f"{submit}.x", "5"), (f"{submit}.y", "5")],
                headers={"Referer": target},
            )
            if not res_html:
                failures += 1
                continue
            visited = {1}
            while True:
                soup = BeautifulSoup(res_html, "lxml")
                grid = soup.find("table", id="gvGazetteList")
                for tr in (grid.find_all("tr") if grid else []):
                    def lbl(key: str) -> str:
                        el = tr.find(id=re.compile(rf"gvGazetteList_{key}_\d+$"))
                        return el.get_text(" ", strip=True) if el else ""
                    gm = CENTRAL_ID_REGEX.search(lbl("lbl_UGID") or tr.get_text(" ", strip=True))
                    d = extract_date_from_text(lbl("lbl_IssueDate")) or day
                    if not gm or not (start_date <= d <= end_date):
                        continue
                    subject = lbl("lbl_Subject")
                    part_text = lbl("lbl_PartSection")
                    if legislative_only and (CENTRAL_PRIVATE_PART_REGEX.search(part_text) or not is_general_legislative_entry(subject)):
                        skipped_private += 1
                        continue
                    serial, pub_year = gm.group(6), gm.group(5)
                    kind = "Extraordinary" if gm.group(2) == "E" else "Weekly"
                    part = re.sub(r"[^0-9A-Za-z]+", "", part_text) or "NA"
                    iso = d.isoformat()
                    alt_years = [str(y) for y in (d.year, int(pub_year) - 1, int(pub_year) + 1) if str(y) != pub_year]
                    items.append(
                        {
                            "series": kind,
                            "issue_date": d,
                            "label": f"{part_text} | {subject}"[:80],
                            "dept": (lbl("lbl_Ministry") or lbl("lbl_Department"))[:60],
                            "url": f"{CENTRAL_BASE}WriteReadData/{pub_year}/{serial}.pdf",
                            "alt_urls": [f"{CENTRAL_BASE}WriteReadData/{y}/{serial}.pdf" for y in dict.fromkeys(alt_years)],
                            "fname": safe_filename(f"{iso}_GoI_{kind}_{part}_{serial}"),
                            "key": f"{iso}-{serial}",
                            "match": rf"(?:_GoI_[A-Za-z]+_[0-9A-Za-z]+_{serial}|central\.[ew]\.\d{{4}}-\d\d-\d\d\.{serial})(?![0-9])",
                        }
                    )
                if grid is None and day == start_date:
                    print(f"  [Gazette of India] no result table for {cat_label} {stamp} (no gazettes that day, or the page changed).")
                pages = sorted({int(x) for tup in re.findall(r"__doPostBack\(&#39;gvGazetteList&#39;,&#39;Page\$(\d+)|__doPostBack\('gvGazetteList','Page\$(\d+)", res_html) for x in tup if x})
                nxt = next((p for p in pages if p not in visited and p > max(visited)), None)
                if nxt is None:
                    break
                visited.add(nxt)
                _a, pf = _aspnet_fields(res_html)
                res_html, _s = _http_text(session, target, method="post",
                                          data=_set_fields(pf, __EVENTTARGET="gvGazetteList", __EVENTARGUMENT=f"Page${nxt}",
                                                           ddlGazetteCategory=category, txtDateFrom=stamp, txtDateTo=stamp),  # type: ignore[arg-type]
                                          headers={"Referer": target})
                if not res_html:
                    failures += 1
                    break
                time.sleep(0.2)
            page_html = res_html or page_html
        print(f"  [Gazette of India] {day}: {len(items)} listed so far")
        day += dt.timedelta(days=1)
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Gazette of India] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} private item(s) skipped.")
    return unique, skipped_private, failures


def scrape_central(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=CENTRAL_BASE)
    items, _priv, failures = central_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items(CENTRAL_FOLDER, items, out_root, session)


# ============================================================================
# Phase 2, Batch D (part 2): Odisha, Jharkhand (shared NIC code above), Andaman & Nicobar, Rajasthan,
# and the Internet-Archive-only states Chhattisgarh, Tripura, Arunachal Pradesh.
# West Bengal has no adapter: see the note at the end of this block.
# ============================================================================

# ---------------------------------------------------------------------------
# Odisha (egazette.odisha.gov.in): CodeIgniter archival searches with a CSRF token kept in the session.
# ---------------------------------------------------------------------------
ODISHA_BASE = "https://egazette.odisha.gov.in/"
ODISHA_PRIVATE_REGEX = re.compile(r"\bchange\s+of\s+(?:name|surname|gender|partnership)|\bpartnership\b", re.IGNORECASE)


def _odisha_search(
    session: requests.Session, kind: str, start_date: dt.date, end_date: dt.date
) -> Tuple[Optional[List[List[object]]], int]:
    """All result rows of extraordinary_archival_search or weekly_archival_search for the dates.
    The first page is a POST (with the form's CSRF token); later pages are GET .../<page> in the same session."""
    page_url = f"{ODISHA_BASE}{kind}_archival"
    text, status = _http_text(session, page_url)
    if status != 200:
        return None, 1
    _a, fields = _aspnet_fields(text)  # plain HTML form: same extraction works
    fields = _set_fields(fields, f_date=start_date.strftime("%d-%m-%Y"), t_date=end_date.strftime("%d-%m-%Y"))
    search_url = f"{ODISHA_BASE}{kind}_archival_search"
    html_text, status = _http_text(session, search_url, method="post", data=fields, headers={"Referer": page_url})  # type: ignore[arg-type]
    if status != 200:
        return None, 1
    out: List[List[object]] = []
    page, last = 1, 1
    while True:
        soup = BeautifulSoup(html_text, "lxml")
        table = max(soup.find_all("table"), key=lambda t: len(t.find_all("tr")), default=None)
        for tr in (table.find_all("tr") if table else []):
            tds = tr.find_all("td", recursive=False)
            a = tr.find("a", href=True)
            if len(tds) >= 4 and a is not None and "download_gazette" in a["href"]:
                out.append([td.get_text(" ", strip=True) for td in tds] + [a["href"].strip()])
        nums = [int(m) for m in re.findall(rf"{kind}_archival_search/(\d+)", html_text)]
        last = max(nums + [last])
        page += 1
        if page > last:
            break
        html_text, status = _http_text(session, f"{search_url}/{page}", headers={"Referer": search_url})
        if status != 200:
            return out, 1
        time.sleep(0.15)
    return out, 0


ODISHA_PRIVATE_SECTIONS: List[Tuple[str, str]] = [
    ("Name-Surname", "change_name_surname"),
    ("Partnership", "change_of_partnership_details"),
    ("Gender", "change_gender"),
]


def _odisha_private_rows(
    session: requests.Session, path: str, start_date: dt.date, end_date: dt.date
) -> Tuple[List[Tuple[dt.date, str, str]], int]:
    """(date, label, pdf url) for every row of one private section dated inside the window.
    These sections have no date search and are not sorted by date, so every page is read
    (10 rows a page; Name/Surname runs to 600+ pages). Page 1 is /<path>; later pages link as
    /<path>/<n> or /website/<path>/<n>."""
    out: List[Tuple[dt.date, str, str]] = []
    first_url = f"{ODISHA_BASE}{path}"
    text, status = _http_text(session, first_url)
    if status != 200:
        return out, 1
    link_rx = re.compile(rf"(https?://[^\s\"']*?/{re.escape(path)}/)(\d+)")
    found = link_rx.findall(text)
    prefix = found[0][0] if found else f"{ODISHA_BASE}{path}/"
    last = max([int(n) for _p, n in found] + [1])
    page = 1
    while True:
        soup = BeautifulSoup(text, "lxml")
        for tr in soup.find_all("tr"):
            a = tr.find("a", href=lambda h: bool(h and h.strip().lower().endswith(".pdf")))
            if a is None:
                continue
            tds = tr.find_all("td")
            d = extract_date_from_text(tds[2].get_text(" ", strip=True)) if len(tds) > 2 else None
            if d and start_date <= d <= end_date:
                label = tds[0].get_text(" ", strip=True) if tds else ""
                out.append((d, label, urljoin(first_url, a["href"].strip())))
        page += 1
        if page > last:
            break
        text, status = _http_text(session, f"{prefix}{page}")
        if status != 200:
            return out, 1
        last = max([int(n) for _p, n in link_rx.findall(text)] + [last])
        time.sleep(0.1)
    return out, 0


def odisha_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. The portal keeps department gazettes and private notices in separate sections.
    The archival searches (extraordinary_archival -> extraordinary_archival_search, weekly_archival ->
    weekly_archival_search) take f_date/t_date as dd-mm-yyyy and return 10 rows a page; they list department
    gazettes only (252 Extraordinary for 16-25 Nov 2025, none of them name changes). Files: download_gazette/<id>
    and download_gazette_weekly/<id>; the PDFs begin with blank lines before %PDF, which the downloader strips.
    The private sections (Name/Surname, Gender, Partnership) sit on separate paginated pages with no date
    search; they are read only with --include-all (see _odisha_private_rows).
    """
    if session is None:
        session = build_http_session(referer=ODISHA_BASE)
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    for kind in ("extraordinary", "weekly"):
        rows, f = _odisha_search(session, kind, start_date, end_date)
        failures += f
        for row in rows or []:
            href = str(row[-1])
            m = re.search(r"download_gazette(?:_weekly)?/(\d+)", href)
            if kind == "weekly":
                week, gno, dtext = str(row[0]), str(row[1]), str(row[2])
                subject, dept = f"Weekly gazette {gno} ({week})", "Odisha Government Press"
            else:
                dept, subject, dtext = str(row[0]), str(row[1]), str(row[2])
                gno = ""
            d = extract_date_from_text(dtext)
            if not m or not d or not (start_date <= d <= end_date):
                continue
            if legislative_only and (ODISHA_PRIVATE_REGEX.search(subject) or not is_general_legislative_entry(subject)):
                skipped_private += 1
                continue
            fid = m.group(1)
            series = "Weekly" if kind == "weekly" else "Extraordinary"
            iso = d.isoformat()
            items.append(
                {
                    "series": series,
                    "issue_date": d,
                    "label": subject[:80],
                    "dept": dept[:60],
                    "url": urljoin(ODISHA_BASE, href),
                    "fname": safe_filename(f"{iso}_Odisha_{series}_{'No' + gno + '_' if gno else ''}{fid}"),
                    "key": f"{iso}-{series}-{fid}",
                    "match": rf"{iso}_Odisha_{series}_(?:No\d+_)?{fid}(?![0-9])",
                }
            )
    if not legislative_only:
        for series, path in ODISHA_PRIVATE_SECTIONS:
            print(f"  [Odisha] Reading the {series} section (no date search on the portal, so every page) ...")
            prow, f = _odisha_private_rows(session, path, start_date, end_date)
            failures += f
            for d, label, url in prow:
                uid = re.sub(r"\.pdf$", "", url.rsplit("/", 1)[-1], flags=re.IGNORECASE)[:12]
                iso = d.isoformat()
                items.append(
                    {
                        "series": series,
                        "issue_date": d,
                        "label": label[:80],
                        "dept": "Private notice",
                        "url": url,
                        "fname": safe_filename(f"{iso}_Odisha_{series}_{uid}"),
                        "key": f"{iso}-{series}-{uid}",
                        "match": rf"{iso}_Odisha_{re.escape(series)}_{re.escape(uid)}",
                    }
                )
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    tail = ("name/gender/partnership sections not read in this mode" if legislative_only
            else "name/gender/partnership sections included")
    print(f"\n  [Odisha] {len(unique)} file(s) listed for {start_date} -> {end_date}; {skipped_private} private item(s) skipped "
          f"({tail}).")
    return unique, skipped_private, failures


def scrape_odisha(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=ODISHA_BASE)
    items, _priv, failures = odisha_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Odisha", items, out_root, session)


# ---------------------------------------------------------------------------
# Andaman & Nicobar (andssw1.and.nic.in/doip): CodeIgniter JSON search. Plain HTTP only (no HTTPS on this host).
# ---------------------------------------------------------------------------
ANDAMAN_BASE = "http://andssw1.and.nic.in/doip/"


def andaman_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. POST index.php/fetch/srchGazette (form fields of home/srchgazette, dates dd-mm-yyyy,
    dddept=0, ddcat=0, a fresh csrf_test_name, header X-Requested-With) returns a JSON list: id, issuedate,
    cattype1, deptname, subject, refnum, issdocavailable. The PDF is uploads/gazette/s/<id>.pdf. The token changes
    after every request, so each search reloads the form first. Only 2018 and 2026 (from March) hold data:
    nothing was posted for 2019-2025, so those dates return nothing here and Internet Archive stops in 2018.
    """
    import json as _json
    if session is None:
        session = build_http_session(referer=ANDAMAN_BASE + "index.php/home/srchgazette")
    items: List[Dict[str, object]] = []
    skipped_private = failures = 0
    for yr in range(start_date.year, end_date.year + 1):
        lo, hi = max(start_date, dt.date(yr, 1, 1)), min(end_date, dt.date(yr, 12, 31))
        page, status = _http_text(session, ANDAMAN_BASE + "index.php/home/srchgazette")
        tm = re.search(r'name="csrf_test_name"\s+value="([^"]+)"', page)
        if status != 200 or not tm:
            failures += 1
            continue
        text, status = _http_text(
            session, ANDAMAN_BASE + "index.php/fetch/srchGazette", method="post",
            data={"csrf_test_name": tm.group(1), "dddept": "0", "ddcat": "0", "txtfileno": "", "txtregistryno": "",
                  "txtrefno": "", "txtkeyword": "", "txtsubject": "", "txtfromdate": lo.strftime("%d-%m-%Y"), "txttodate": hi.strftime("%d-%m-%Y")},
            headers={"X-Requested-With": "XMLHttpRequest", "Referer": ANDAMAN_BASE + "index.php/home/srchgazette"},
        )
        try:
            records = _json.loads(text) if status == 200 else None
        except ValueError:
            records = None
        if not isinstance(records, list):
            failures += 1
            continue
        for rec in records:
            d = extract_date_from_text(str(rec.get("issuedate", "")))
            rid = str(rec.get("id", ""))
            if not d or not rid or not (start_date <= d <= end_date):
                continue
            subject = str(rec.get("subject", ""))
            if legislative_only and not is_general_legislative_entry(subject):
                skipped_private += 1
                continue
            kind = "Weekly" if str(rec.get("cattype", "")) == "2" else "Extraordinary"
            iso = d.isoformat()
            items.append(
                {
                    "series": kind,
                    "issue_date": d,
                    "label": html.unescape(subject)[:80],
                    "dept": str(rec.get("deptname", ""))[:60],
                    "url": f"{ANDAMAN_BASE}uploads/gazette/s/{rid}.pdf",
                    "alt_urls": [f"{ANDAMAN_BASE}uploads/gazette/p/{rid}.pdf", f"{ANDAMAN_BASE}uploads/gazette/w/{rid}.pdf"],
                    "fname": safe_filename(f"{iso}_Andaman_{kind}_{rid}"),
                    "key": f"{iso}-{rid}",
                    "match": rf"(?:_Andaman_[A-Za-z]+_{rid}|andaman\.{iso}\.{rid})(?![0-9])",
                }
            )
    items.sort(key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    unique = _dedupe_fnames(items)
    print(f"\n  [Andaman & Nicobar] {len(unique)} file(s) listed for {start_date} -> {end_date} "
          f"(the portal holds 2018 and March 2026 onwards only).")
    return unique, skipped_private, failures


def scrape_andaman(start_date: dt.date, end_date: dt.date, out_root: Path, legislative_only: bool = True) -> List[Dict[str, str]]:
    session = build_http_session(referer=ANDAMAN_BASE + "index.php/home/srchgazette")
    items, _priv, failures = andaman_listing(start_date, end_date, legislative_only, session)
    for _ in range(failures):
        note_failure()
    return download_listed_items("Andaman & Nicobar", items, out_root, session)


# ---------------------------------------------------------------------------
# Rajasthan (reams.rajasthan.gov.in): the portal lists, Internet Archive supplies the files.
# ---------------------------------------------------------------------------
RAJASTHAN_BASE = "https://reams.rajasthan.gov.in/PrintingStationary/"


def rajasthan_listing(
    start_date: dt.date,
    end_date: dt.date,
    legislative_only: bool = True,
    session: Optional[requests.Session] = None,
) -> Tuple[List[Dict[str, object]], int, int]:
    """
    Verified live 03-12-2026. GuestSearch?Searchcategory=Extra Ordinary / Ordinary is a form (anti-forgery token,
    ControlsList[i].ControlName/ControlID/value); 'Date of Publication' takes ONE date as dd-mm-yyyy, so the listing
    runs one search per day and category, posting the form as multipart to /PrintingStationary/Search. The result
    table gives the Main Document ref, date, category, Part and department; each row's document form carries
    DC.DocumentID, which is also the Internet Archive id (in.gazette.rajasthan_extraordinary.<date>.<id>).
    The guest search lists government documents only; citizens' name changes are separate records that it does not
    show. Its documents open only in a viewer on port 9080 (no plain PDF), so the files come from Internet Archive
    and this listing is the portal count the archive is checked against.
    """
    if session is None:
        session = build_http_session(referer=RAJASTHAN_BASE + "GuestSearch")
    items: List[Dict[str, object]] = []
    failures = 0
    for category, ia_family in (("Extra Ordinary", "rajasthan_extraordinary"), ("Ordinary", "rajasthan_ordinary")):
        page, status = _http_text(session, f"{RAJASTHAN_BASE}GuestSearch?Searchcategory={quote(category)}")
        if status != 200:
            failures += 1
            continue
        _a, fields = _aspnet_fields(page)
        soup = BeautifulSoup(page, "lxml")
        date_value_name = ""
        for inp in soup.select('input[name$=".ControlName"]'):
            if re.search(r"Date of Publication", inp.get("value", ""), re.IGNORECASE):
                date_value_name = inp["name"].replace(".ControlName", ".value")
        if not date_value_name:
            failures += 1
            continue
        day = start_date
        while day <= end_date:
          page_no, total = 1, None
          while True:
            # The search pages its results ('Showing 10 of 18 Records'); min = page number, max = page size (up to 100).
            form = _set_fields([(k, v) for k, v in fields if k != "Search"], **{date_value_name: day.strftime("%d-%m-%Y")}) + [("min", str(page_no)), ("max", "100")]
            text = ""
            for attempt in range(1, 4):
                try:
                    r = session.post(RAJASTHAN_BASE + "Search", files=[(k, (None, v)) for k, v in form], timeout=90,
                                     headers={"Referer": f"{RAJASTHAN_BASE}GuestSearch?Searchcategory={quote(category)}"})
                    if r.status_code == 200:
                        text = r.content.decode("utf-8", errors="replace")
                        break
                except Exception:
                    pass
                time.sleep(1.5 * attempt)
            tm_total = re.search(r"Showing\s+\d+\s+of\s+(\d+)\s+Records", text)
            total = int(tm_total.group(1)) if tm_total else 0
            if not text:
                failures += 1
            elif text.lstrip().startswith("<"):
                for tr in BeautifulSoup(text, "lxml").find_all("tr"):
                    did = tr.find("input", attrs={"name": "DC.DocumentID"})
                    tds = tr.find_all("td", recursive=False)
                    if did is None or len(tds) < 5:
                        continue
                    doc_id = did.get("value", "")
                    cells = [td.get_text(" ", strip=True) for td in tds]
                    part = next((c for c in cells if re.match(r"Part\b", c)), "")
                    iso = day.isoformat()
                    items.append(
                        {
                            "series": "Extraordinary" if category == "Extra Ordinary" else "Ordinary",
                            "issue_date": day,
                            "label": f"{part} | ref {cells[1]}"[:80],
                            "dept": (tr.find("input", attrs={"name": "DC.DepartmentName"}) or {}).get("value", "")[:60],  # type: ignore[union-attr]
                            # Internet Archive copy, so the verification can fill a gap straight from it
                            "url": f"https://archive.org/download/in.gazette.{ia_family}.{iso}.{doc_id}/{doc_id}.pdf",
                            "fname": f"IA_{ia_family}.{iso}.{doc_id}.pdf",
                            "key": f"{iso}-{doc_id}",
                            "match": rf"rajasthan(?:_extraordinary|_ordinary)?\.\d{{4}}-\d\d-\d\d\.(?:(?:extra)?ordinary-)?{doc_id}(?![0-9])",
                        }
                    )
            if not text or page_no * 100 >= total:
                break
            page_no += 1
          day += dt.timedelta(days=1)
          time.sleep(0.15)
    by_key: Dict[str, Dict[str, object]] = {}
    for it in items:
        by_key.setdefault(str(it["key"]), it)
    unique = sorted(by_key.values(), key=lambda it: (it["issue_date"], str(it["fname"])))  # type: ignore[arg-type,return-value]
    print(f"\n  [Rajasthan] portal lists {len(unique)} government document(s) for {start_date} -> {end_date}.")
    return unique, 0, failures


# ---------------------------------------------------------------------------
# States whose portal cannot be used: Internet Archive is the route.
# ---------------------------------------------------------------------------
IA_ONLY_REASONS: Dict[str, str] = {
    "chhattisgarh": "the portal (egazette.cg.nic.in) did not load at all in repeated tries on 03-12-2026",
    "tripura": "the portal's only listing is a search behind a CAPTCHA, which this platform does not bypass",
    "arunachal": "the portal's TLS certificate has expired (printing.arunachal.gov.in)",
    "rajasthan": "the portal shows documents only in a viewer on port 9080, with no plain PDF; it is used to list, not to download",
}


def scrape_ia_only(state_key: str, name: str) -> List[Dict[str, str]]:
    print(f"  [{name}] {IA_ONLY_REASONS.get(state_key, 'no usable portal')}; Internet Archive is the route.")
    return []


def _ia_keep_chhattisgarh(ident: str, legislative_only: bool) -> bool:
    """Weekly issues are stored per Part. Part 3(1) ('advertisements and other notices') carries the name changes
    (227 in issue 47 of 21-11-2025); Part 3(2) is statistics and stays."""
    return not (legislative_only and re.search(r"\.weekly\.\d{4}-\d\d-\d\d\.\d+-3_1$", ident))


# Default-mode check on the whole IA description (for states whose category, not subject, marks private items).
IA_DESC_RAW_PRIVATE: Dict[str, "re.Pattern[str]"] = {
    "tripura": re.compile(r"Category:\s*Affidavit", re.IGNORECASE),
    "rajasthan": re.compile(r"Document Type:\s*[^|<]*?(?:Name\s*Ch|Partnership)", re.IGNORECASE),
    "odisha": re.compile(r"Subject:\s*Change\s+of\s+(?:Name|Surname|Gender|Partnership)", re.IGNORECASE),
}


def ia_number_gaps(state_key: str, docs: List[Dict[str, str]]) -> None:
    """Numbering check used in place of a portal count where the portal cannot be read. Groups IA items by
    gazette type and year and prints any gazette numbers missing between the lowest and highest seen."""
    seqs: Dict[Tuple[str, str], Set[int]] = {}
    for doc in docs:
        desc = re.sub(r"<[^>]+>", " ", str(doc.get("description", "")))
        tm = re.search(r"Gazette Type:\s*([A-Za-z\-]+)", desc)
        nm = re.search(r"Gazette Number:\s*(\d+)(?:-(\d{4}))?(/Ext)?", desc)
        dm = re.search(r"(\d{4})-\d\d-\d\d", str(doc.get("date", "")))
        if not nm:
            continue
        kind = "Extraordinary" if (nm.group(3) or (tm and tm.group(1).lower().startswith("extra"))) else "Ordinary"
        year = nm.group(2) or (dm.group(1) if dm else "?")
        seqs.setdefault((kind, year), set()).add(int(nm.group(1)))
    for (kind, yr), nums in sorted(seqs.items()):
        missing = sorted(set(range(min(nums), max(nums) + 1)) - nums)
        for n in missing:
            note_missing(f"{kind} No. {n} ({yr})",
                         "Gazette number missing from the sequence on Internet Archive; the official site could not be checked")
        print(f"  [IA CHECK] {state_key} {kind} {yr}: gazette numbers {min(nums)}-{max(nums)} present"
              + (f"; MISSING in Internet Archive: {', '.join(map(str, missing[:30]))}" if missing else "; no gaps."))


# Tripura is left out: its archive numbers are not one running sequence, so a gap check reports false gaps.
IA_GAP_CHECK_STATES: Set[str] = {"haryana", "chhattisgarh", "arunachal"}

# The same document under several IA series (Rajasthan: rajasthan_extraordinary, rajasthan, rajasthan_ordinary).
# Items are queried series by series in IA_SOURCES order, so the first series wins.
IA_DEDUPE_ID: Dict[str, "re.Pattern[str]"] = {
    "rajasthan": re.compile(r"\.(?:(?:extra)?ordinary-)?(\d+)$"),
}

# West Bengal: no adapter. The Kolkata Gazette's government Parts (I, III, IV) are printed by Saraswaty Press and
# posted only on individual department websites; no state portal lists them. The one gazette portal,
# wbgazettepart2.in, carries only Part II (private change of name, surname, gender and notices), which default
# mode excludes. Internet Archive holds only 1946-era volumes. Checked 03-12-2026.


# state key -> (Internet Archive identifier prefixes, output folder used by that adapter)
IA_SOURCES: Dict[str, Tuple[Tuple[str, ...], str]] = {
    "gujarat": (("in.gazette.gujarat.",), "Gujarat"),
    "punjab": (("in.gazette.punjabdsa.",), "Punjab"),
    "hp": (("in.gazette.himachal.",), "HP"),
    "kerala": (("in.gazette.keralacompose.",), "Kerala"),
    "uttarakhand": (("in.gazette.uttarakhand_",), "Uttarakhand"),
    "jk": (("in.gazette.jammuandkashmir.",), "J&K"),
    "lakshadweep": (("in.gazette.lakshadweep.",), "Lakshadweep"),
    "chandigarh": (("in.gazette.chandigarh.",), "Chandigarh"),
    "up": (("in.gazette.uttarpradesh_",), "UP"),
    "sikkim": (("in.gazette.sikkim.",), "Sikkim"),
    "maharashtra": (("in.gazette.maharashtra.",), "Maharashtra"),
    "assam": (("in.gazette.assam_",), "Assam"),
    "ladakh": (("in.gazette.ladakh.",), "Ladakh"),
    "puducherry": (("in.gazette.puducherry.",), "Puducherry"),
    "dnhdd": (("in.gazette.dadranagarhaveli.",), "DNH&DD"),
    "madhyapradesh": (("in.gazette.madhya.",), "Madhya Pradesh"),
    "tamilnadu": (("in.gazette.tamilnadu.",), "Tamil Nadu"),
    "meghalaya": (("in.gazette.meghalaya.",), "Meghalaya"),
    "nagaland": (("in.gazette.nagaland.",), "Nagaland"),
    # Karnataka: only the karnataka_erp series (one item per file, named by the portal's file serial).
    # karnataka_d and karnataka_eo repeat the same files under reference numbers.
    "karnataka": (("in.gazette.karnataka_erp.",), "Karnataka"),
    "andhrapradesh": (("in.gazette.andhra_extraordinary.", "in.gazette.andhra_weekly.", "in.gazette.andhra_new."), "Andhra Pradesh"),
    "bihar": (("in.gazette.bihar.",), "Bihar"),  # Internet Archive's Bihar items stop in 2018
    "haryana": (("in.gazette.haryana.",), "Haryana"),
    "telangana": (("in.gazette.telangana.",), "Telangana"),
    "manipur": (("in.gazette.manipur.",), "Manipur"),
    "mizoram": (("in.gazette.mizoram.",), "Mizoram"),  # Internet Archive's Mizoram items stop in January 2024
    "delhi": (("in.gazette.delhi.",), "Delhi"),
    "central": (("in.gazette.central.",), "Gazette of India"),
    "odisha": (("in.gazette.odisha_egaz.",), "Odisha"),
    "jharkhand": (("in.gazette.jharkhand.",), "Jharkhand"),
    "andaman": (("in.gazette.andaman.",), "Andaman & Nicobar"),  # Internet Archive's items stop in 2018
    # Rajasthan: the bare 'rajasthan.' series repeats files of the other two; identical files are skipped by checksum.
    "rajasthan": (("in.gazette.rajasthan_extraordinary.", "in.gazette.rajasthan_ordinary.", "in.gazette.rajasthan."), "Rajasthan"),
    "chhattisgarh": (("in.gazette.chhattisgarh.",), "Chhattisgarh"),
    # Tripura: tripura_new repeats tripura_extraordinary under other numbers, so it is left out.
    "tripura": (("in.gazette.tripura_extraordinary.", "in.gazette.tripura_ordinary."), "Tripura"),
    "arunachal": (("in.gazette.arunachal.",), "Arunachal Pradesh"),
}


def _ia_keep_puducherry(ident: str, legislative_only: bool) -> bool:
    """Internet Archive holds each Puducherry weekly issue whole (-combined) and by section.
    Default mode: sections without the Announcement (private affidavits); unfiltered: the whole issue."""
    if "ordinary-issue-" not in ident or "extraordinary" in ident:
        return True
    if ident.endswith("-combined"):
        return not legislative_only
    if legislative_only:
        return not re.search(r"-announcements?$", ident)
    return False


def _ia_keep_tamilnadu(ident: str, legislative_only: bool) -> bool:
    """Default mode drops only Part VI Section 4 of the weekly issue (change of name, private advertisements)."""
    return not (legislative_only and re.search(r"Part-VI_Section-4(?![0-9A-Za-z])", ident))


# state key -> function(identifier, legislative_only) -> keep? Applied before any download.
IA_ITEM_FILTERS = {
    "puducherry": _ia_keep_puducherry,
    "tamilnadu": _ia_keep_tamilnadu,
    "chhattisgarh": _ia_keep_chhattisgarh,
}

MP_IA_PART_REGEX = re.compile(r"^Ordinary_\d+_Part-(\d+)\.pdf$", re.IGNORECASE)


def _ia_files_madhyapradesh(
    ident: str, pdfs: List[Dict[str, object]], legislative_only: bool
) -> Optional[Tuple[List[Tuple[Dict[str, object], str]], int]]:
    """An Internet Archive item for a Madhya Pradesh weekly issue holds Part 1 to 4 as separate PDFs
    (Ordinary_48_Part-1.pdf ...), each next to a '_text' derivative. Returns ([(file, saved name)], skipped);
    default mode skips Part 3. None means: not a weekly issue, use the usual first-PDF rule."""
    if not ident.endswith(".Ordinary"):
        return None
    chosen: List[Tuple[Dict[str, object], str]] = []
    skipped = 0
    for f in pdfs:
        m = MP_IA_PART_REGEX.match(str(f.get("name", "")))
        if not m:
            continue
        if legislative_only and int(m.group(1)) == 3:
            skipped += 1
            continue
        chosen.append((f, f"IA_{ident[len('in.gazette.'):]}_Part-{m.group(1)}"))
    return chosen, skipped


# state key -> function(identifier, pdf file list, legislative_only) -> files to take, for items with several PDFs
IA_FILE_SELECTORS = {
    "madhyapradesh": _ia_files_madhyapradesh,
}

KERALA_PART_IV_REGEX = re.compile(r"\bPart\s*(?:IV|4)\b", re.IGNORECASE)

# States where Internet Archive is the FIRST route, because the portal is too slow
# (Uttarakhand serves about 60 KB/s, with single files up to 25 MB). The portal then only
# covers dates that Internet Archive has not reached yet. `--portal-first` turns this off.
IA_FIRST_STATES: Set[str] = {"uttarakhand", "haryana", "chhattisgarh", "tripura", "arunachal", "rajasthan"}
IA_FIRST_REASONS: Dict[str, str] = {
    "haryana": "the portal's TLS certificate is invalid for its host name",
    "chhattisgarh": "the portal does not load",
    "tripura": "the portal's listing sits behind a CAPTCHA",
    "arunachal": "the portal's TLS certificate has expired",
    "rajasthan": "the portal has no plain PDF downloads (viewer only)",
}

# Filled by ia_fallback on every call, read by main() to decide what the portal still has to do.
IA_LAST_STATS: Dict[str, object] = {"ok": False, "items": 0, "max_date": None}

# Uttarakhand issue key, the same on the portal file name and the IA identifier, e.g. 3353-091225162113
UTTARAKHAND_KEY_REGEX = re.compile(r"(\d{3,6}-\d{12})")
UTTARAKHAND_NAME_CHANGE_REGEX = re.compile(r"name[\s\-]*change", re.IGNORECASE)


def _uttarakhand_ia_fields(doc: Dict[str, str]) -> Tuple[str, str, str, str]:
    """(family, department, subject, key) from an Uttarakhand IA item. Families: daily, weekly, new."""
    ident = str(doc.get("identifier", ""))
    fam_m = re.search(r"uttarakhand_(daily|weekly|new)\b", ident)
    family = fam_m.group(1) if fam_m else "daily"
    desc = re.sub(r"<[^>]+>", " ", str(doc.get("description", "")))
    dept_m = re.search(r"(?:Notifications\.)?Department:\s*(.+?)\s*(?:Subject:|Notifications\.|Notification Number:|Gazette Source:|$)", desc)
    subj_m = re.search(r"(?:Notifications\.)?Subject:\s*(.+?)\s*(?:Notification Number:|Notifications\.|Gazette Source:|$)", desc)
    cat_m = re.search(r"Notifications\.Category:\s*(.+?)\s*Notifications\.", desc)
    subject = (subj_m.group(1) if subj_m else (cat_m.group(1) if cat_m else "")).strip()
    key_m = UTTARAKHAND_KEY_REGEX.search(ident)
    return family, (dept_m.group(1).strip() if dept_m else ""), subject, (key_m.group(1) if key_m else "")


def ia_title_is_private(state_key: str, title: str) -> bool:
    """Default-mode check on an Internet Archive item title (same exclusions as the portal adapters).
    Gujarat Part-II is NOT decided here: see ia_fallback (department + first-page check)."""
    if not is_general_legislative_entry(title):
        return True
    if state_key == "gujarat":
        return False
    if state_key == "maharashtra":
        return bool(MAHARASHTRA_EXCLUDED_SECTION_REGEX.search(title))
    if state_key == "kerala":
        return "extraordinary" not in title.lower() and bool(KERALA_PART_IV_REGEX.search(title))
    return False


def _md5_file(path: Path) -> str:
    h = hashlib.md5()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ia_fallback(
    state_key: str,
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    workers: int = 6,
) -> List[Dict[str, str]]:
    """
    Fill gaps from Internet Archive for one state and date range.
    An IA item is skipped when a local PDF in the state's year folders has the same MD5,
    or the same size within 2 bytes (the portal and IA copies can differ by a trailing byte).
    Saved files are prefixed `IA_` and logged with category 'Internet Archive fallback'.
    """
    IA_LAST_STATS.update({"ok": False, "items": 0, "max_date": None})
    if state_key not in IA_SOURCES:
        return []
    prefixes, folder = IA_SOURCES[state_key]
    session = build_http_session(referer="https://archive.org/")
    q_ids = " OR ".join(f"identifier:{p}*" for p in prefixes)
    query = f"({q_ids}) AND date:[{start_date.isoformat()} TO {end_date.isoformat()}]"
    print(f"\n  [IA FALLBACK] Checking Internet Archive for {folder} ({start_date} -> {end_date}) ...")

    items: List[Dict[str, str]] = []
    page = 1
    while True:
        params = [("q", query), ("fl[]", "identifier"), ("fl[]", "title"), ("fl[]", "date"), ("fl[]", "description"),
                  ("sort[]", "date asc"), ("rows", "500"), ("page", str(page)), ("output", "json")]
        try:
            r = session.get("https://archive.org/advancedsearch.php", params=params, timeout=60)
            r.raise_for_status()
            resp = r.json().get("response", {})
        except Exception as e:
            print(f"  [IA FALLBACK] Search failed: {e}")
            return []
        docs = resp.get("docs", [])
        items.extend(docs)
        if not docs or page * 500 >= resp.get("numFound", 0):
            break
        page += 1
    print(f"  [IA FALLBACK] Internet Archive holds {len(items)} item(s) in range.")
    IA_LAST_STATS["ok"] = True
    IA_LAST_STATS["items"] = len(items)
    _dates = [extract_date_from_text(str(d.get("date", ""))[:10]) for d in items]
    _dates = [x for x in _dates if x]
    IA_LAST_STATS["max_date"] = max(_dates) if _dates else None
    if not items:
        return []
    if state_key in IA_GAP_CHECK_STATES:
        ia_number_gaps(state_key, items)
    dedupe_rx = IA_DEDUPE_ID.get(state_key)
    if dedupe_rx is not None:
        seen_ids: Set[str] = set()
        kept_items = []
        for doc in items:
            m_id = dedupe_rx.search(str(doc.get("identifier", "")))
            if m_id and m_id.group(1) in seen_ids:
                continue
            if m_id:
                seen_ids.add(m_id.group(1))
            kept_items.append(doc)
        if len(kept_items) < len(items):
            print(f"  [IA FALLBACK] {len(items) - len(kept_items)} item(s) repeat a document already listed in another series; skipped.")
        items = kept_items

    # Index local PDFs by size (cheap); hash only when a size is close to an IA candidate.
    size_index: Dict[int, List[Path]] = {}
    for yr in years_in_range(start_date, end_date):
        ydir = out_root / folder / yr
        if ydir.exists():
            for pth in ydir.rglob("*.pdf"):
                try:
                    size_index.setdefault(pth.stat().st_size, []).append(pth)
                except OSError:
                    pass
    md5_cache: Dict[Path, str] = {}

    def already_have(size: int, md5: str) -> bool:
        # Exact copies only. Two different gazettes can differ in size by a byte or two
        # (Tripura 2149 vs 2093, Haryana 2739 vs 2736), so size alone proves nothing.
        if not md5:
            return False
        for pth in size_index.get(size, []):
            if pth not in md5_cache:
                md5_cache[pth] = _md5_file(pth)
            if md5_cache[pth] == md5:
                return True
        return False

    def near_copy(data: bytes) -> bool:
        # Same file with a trailing-byte difference (newline or padding after %%EOF).
        core = data.rstrip(b"\r\n\x00 ")
        for sz in range(len(data) - 2, len(data) + 3):
            for pth in size_index.get(sz, []):
                try:
                    if pth.read_bytes().rstrip(b"\r\n\x00 ") == core:
                        return True
                except OSError:
                    pass
        return False

    # Uttarakhand: the archive holds every notification twice (uttarakhand_new and uttarakhand_daily share
    # one issue key). Keep one copy, and treat a local file with the same key as already downloaded.
    local_keys: Set[str] = set()
    if state_key == "uttarakhand":
        for _paths in size_index.values():
            for _pth in _paths:
                local_keys.update(UTTARAKHAND_KEY_REGEX.findall(_pth.name))
        _rank = {"daily": 0, "weekly": 0, "new": 1}
        _seen: Set[str] = set()
        _unique: List[Dict[str, str]] = []
        for _doc in sorted(items, key=lambda d: _rank.get(_uttarakhand_ia_fields(d)[0], 0)):
            _key = _uttarakhand_ia_fields(_doc)[3]
            if _key and _key in _seen:
                continue
            if _key:
                _seen.add(_key)
            _unique.append(_doc)
        print(f"  [IA FALLBACK] {len(items) - len(_unique)} duplicate copy(ies) dropped; {len(_unique)} unique item(s).")
        items = _unique

    metadata_rows: List[Dict[str, str]] = []
    counts = {"private": 0, "have": 0}
    lock = threading.Lock()

    def process(doc: Dict[str, str]) -> List[Dict[str, str]]:
        ident = str(doc.get("identifier", ""))
        title = str(doc.get("title", ""))
        desc_plain = re.sub(r"<[^>]+>", " ", str(doc.get("description", "")))
        fname_override = ""
        if legislative_only and ia_title_is_private(state_key, title):
            with lock:
                counts["private"] += 1
            return []
        raw_rx = IA_DESC_RAW_PRIVATE.get(state_key)
        if legislative_only and raw_rx is not None and raw_rx.search(desc_plain):
            with lock:
                counts["private"] += 1
            return []
        if legislative_only and ia_desc_is_private(state_key, desc_plain):
            with lock:
                counts["private"] += 1
            return []
        item_filter = IA_ITEM_FILTERS.get(state_key)
        if item_filter and not item_filter(ident, legislative_only):
            with lock:
                counts["private"] += 1
            return []
        if state_key == "uttarakhand":
            family, dept, subject, key = _uttarakhand_ia_fields(doc)
            if legislative_only and (
                UTTARAKHAND_NAME_CHANGE_REGEX.search(desc_plain) or not is_general_legislative_entry(f"{subject} {dept}")
            ):
                with lock:
                    counts["private"] += 1
                return []
            if key and key in local_keys:
                with lock:
                    counts["have"] += 1
                return []
            _d0 = extract_date_from_text(str(doc.get("date", ""))[:10])
            label = "Weekly" if family == "weekly" else "Daily"
            fname_override = f"IA_{_d0.isoformat() if _d0 else 'undated'}_{label}_{subject or 'Notification'}_{dept}_{key or ident}"
        needs_check = False
        if legislative_only and state_key == "gujarat":
            m_dep = re.search(r"Department:\s*(.+?)\s*Part Number", desc_plain)
            needs_check = gujarat_part_two_status(title, m_dep.group(1) if m_dep else "") == "check"
        try:
            meta = session.get(f"https://archive.org/metadata/{ident}/files", timeout=45).json().get("result", [])
        except Exception:
            return []
        pdfs = [f for f in meta if str(f.get("name", "")).lower().endswith(".pdf")]
        pdfs.sort(key=lambda f: 0 if f.get("source") == "original" else 1)
        if not pdfs:
            return []
        chosen: List[Tuple[Dict[str, object], str]] = [(pdfs[0], "")]
        selector = IA_FILE_SELECTORS.get(state_key)
        if selector:
            picked = selector(ident, pdfs, legislative_only)
            if picked is not None:
                chosen, n_skipped = picked
                if n_skipped:
                    with lock:
                        counts["private"] += n_skipped
        d = extract_date_from_text(str(doc.get("date", ""))[:10])
        yr_str = str(d.year) if d else str(start_date.year)
        out_dir = out_root / folder / yr_str
        records: List[Dict[str, str]] = []
        for fobj, name_override in chosen:
            try:
                fsize = int(fobj.get("size") or 0)
            except ValueError:
                fsize = 0
            with lock:
                have = (state_key != "uttarakhand") and bool(fsize) and already_have(fsize, str(fobj.get("md5", "")))
                if have:
                    counts["have"] += 1
            if have:
                continue
            out_dir.mkdir(parents=True, exist_ok=True)
            dest = out_dir / safe_filename(name_override or fname_override or f"IA_{ident[len('in.gazette.'):]}")
            if dest.exists() and dest.stat().st_size > 1024:
                with lock:
                    counts["have"] += 1
                continue
            url = f"https://archive.org/download/{ident}/{quote(str(fobj['name']))}"
            data = b""
            for attempt in range(1, 4):
                try:
                    pr = session.get(url, timeout=120, allow_redirects=True)
                    if pr.status_code in (429, 500, 502, 503, 504):
                        time.sleep(3 * attempt)
                        continue
                    data = pr.content
                    break
                except Exception:
                    time.sleep(3 * attempt)
            if not data.startswith(b"%PDF-") or len(data) < 1024:
                print(f"    [IA FAIL] {ident}")
                continue
            with lock:
                dup = near_copy(data)
                if dup:
                    counts["have"] += 1
            if dup:
                continue
            if needs_check and pdf_is_private_notice(data):
                with lock:
                    counts["private"] += 1
                continue
            dest.write_bytes(data)
            with lock:
                size_index.setdefault(len(data), []).append(dest)
            print(f"    [IA OK ] {dest.name} ({len(data) // 1024} KB)")
            records.append(
                {
                    "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                    "state": folder,
                    "notification_date": d.isoformat() if d else "",
                    "year": yr_str,
                    "category_or_part": f"Internet Archive fallback | {title[:80]}",
                    "filename": dest.name,
                    "status": "ia_fallback",
                    "source_url": url,
                    "saved_path": str(dest),
                }
            )
        return records

    # Parallel downloads: Internet Archive handles several connections fine, and each file is small.
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        for recs in pool.map(process, items):
            metadata_rows.extend(recs)

    print(
        f"  [IA FALLBACK] Added {len(metadata_rows)} file(s); {counts['have']} already on disk; "
        f"{counts['private']} private item(s) skipped."
    )
    return metadata_rows


# ============================================================================
# Verification of Internet Archive results against the portal
# ============================================================================

# States with a listing-only portal check (the portal's own count, with no PDF downloads).
# A lister returns (items, private_skipped, api_failures); each item has key, issue_date, url, fname, label, dept, series.
PORTAL_LISTERS = {
    "uttarakhand": uttarakhand_listing,
    "ladakh": ladakh_listing,
    "puducherry": puducherry_listing,
    "dnhdd": dnhdd_listing,
    "madhyapradesh": mp_listing,
    "tamilnadu": tamilnadu_listing,
    "meghalaya": meghalaya_listing,
    "nagaland": nagaland_listing,
    "karnataka": karnataka_listing,
    "andhrapradesh": andhra_listing,
    "bihar": bihar_listing,
    "telangana": telangana_listing,
    "manipur": manipur_listing,
    "mizoram": mizoram_listing,
    "delhi": delhi_listing,
    "central": central_listing,
    "odisha": odisha_listing,
    "jharkhand": jharkhand_listing,
    "andaman": andaman_listing,
    "rajasthan": rajasthan_listing,
}
PORTAL_SESSION_LEGACY_TLS = {"uttarakhand"}


def verify_against_portal(
    state_key: str,
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    fetch_missing: bool = True,
) -> Tuple[Dict[str, object], List[Dict[str, str]]]:
    """
    Compare what is on disk with what the portal lists for the same dates and filter, then download whatever
    the portal has and the disk lacks. Run after every use of Internet Archive.
    Returns (summary, new_csv_rows). summary: checked, portal, present, missing_after, fetched, extras.
    """
    summary: Dict[str, object] = {"checked": False, "portal": 0, "present": 0, "missing_after": 0, "fetched": 0, "extras": 0}
    folder = IA_SOURCES[state_key][1] if state_key in IA_SOURCES else state_key
    lister = PORTAL_LISTERS.get(state_key)
    if lister is None:
        print(f"\n  [VERIFY] {folder}: no listing-only portal check exists yet, so the Internet Archive result "
              f"is NOT verified against the portal.")
        return summary, []

    print(f"\n  [VERIFY] Checking {folder} on disk against the portal's own list ({start_date} -> {end_date}) ...")
    portal_url = next((pf.portal_url for pf in PORTAL_REGISTRY.values() if pf.key == state_key), "")
    session = build_http_session(referer=portal_url or None, legacy_tls=state_key in PORTAL_SESSION_LEGACY_TLS)
    items, _private, api_failures = lister(start_date, end_date, legislative_only, session)
    if api_failures or not items:
        print(f"  [VERIFY] Could not get a usable portal listing ({api_failures} API failure(s), {len(items)} item(s)). "
              f"Result NOT verified.")
        return summary, []
    summary["checked"] = True
    summary["portal"] = len(items)

    # Every PDF in the state's year folders, with and without the IA_ prefix, indexed by issue key.
    # Neighbouring years are scanned too: a file can sit in a different year folder from its issue date.
    disk_names: List[str] = []
    for yr in range(start_date.year - 1, end_date.year + 2):
        ydir = out_root / folder / str(yr)
        if ydir.exists():
            disk_names.extend(p.name for p in ydir.rglob("*.pdf"))
    disk_blob = "\n".join(disk_names)

    def on_disk(it: Dict[str, object]) -> bool:
        pattern = it.get("match")
        if pattern:
            return bool(re.search(str(pattern), disk_blob, re.IGNORECASE))
        key = str(it.get("key", ""))
        return bool(key) and key in disk_blob

    missing = [it for it in items if not on_disk(it)]
    summary["present"] = len(items) - len(missing)
    print(f"  [VERIFY] Portal lists {len(items)} item(s); {summary['present']} are on disk; {len(missing)} missing.")

    new_rows: List[Dict[str, str]] = []
    unresolved: List[Dict[str, object]] = []
    if missing and fetch_missing:
        print(f"  [VERIFY] Fetching the {len(missing)} missing item(s) from the portal ...")
        seen_h: Set[str] = set()
        for it in missing:
            issue_date: dt.date = it["issue_date"]  # type: ignore[assignment]
            fname, url = str(it["fname"]), str(it["url"])
            out_dir = out_root / folder / str(issue_date.year)
            out_dir.mkdir(parents=True, exist_ok=True)
            dest = out_dir / fname
            try:
                pr = session.get(url, timeout=180)
                data = pr.content
            except Exception as e:
                print(f"    [VERIFY FAIL] {fname}: {e}")
                unresolved.append(it)
                continue
            if pr.status_code != 200 or not data.startswith(b"%PDF-") or len(data) < 1024:
                print(f"    [VERIFY FAIL] {url}: not a PDF (HTTP {pr.status_code}, {len(data)} bytes)")
                unresolved.append(it)
                continue
            h = sha256_bytes(data)
            if h in seen_h:
                continue
            seen_h.add(h)
            dest.write_bytes(data)
            print(f"    [VERIFY OK ] {fname} ({len(data) // 1024} KB)")
            new_rows.append(
                {
                    "timestamp": dt.datetime.now().isoformat(timespec="seconds"),
                    "state": folder,
                    "notification_date": issue_date.isoformat(),
                    "year": str(issue_date.year),
                    "category_or_part": f"{it.get('series', '')} | {it.get('label', '')} | {it.get('dept', '')}"[:120],
                    "filename": fname,
                    "status": "verify_fill",
                    "source_url": url,
                    "saved_path": str(dest),
                }
            )
    else:
        unresolved = missing

    summary["fetched"] = len(new_rows)
    summary["missing_after"] = len(unresolved)

    # Files on disk in this window that the portal list does not contain (kept for information).
    ia_files = [n for n in disk_names if n.startswith("IA_")]

    def listed(name: str) -> bool:
        for it in items:
            pattern = it.get("match")
            if pattern and re.search(str(pattern), name, re.IGNORECASE):
                return True
            if not pattern and str(it.get("key", "")) and str(it["key"]) in name:
                return True
        return False

    summary["extras"] = sum(1 for n in ia_files if not listed(n))

    report_dir = out_root / folder / "_verification"
    report_dir.mkdir(parents=True, exist_ok=True)
    report = report_dir / f"{state_key}_{start_date.isoformat()}_{end_date.isoformat()}.csv"
    unresolved_keys = {str(u["key"]) for u in unresolved}
    fetched_keys = {str(it["key"]) for it in missing} - unresolved_keys
    with open(report, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["key", "issue_date", "series", "department", "label", "url", "result"])
        for it in items:
            k = str(it["key"])
            result = "unresolved" if k in unresolved_keys else ("fetched from portal" if k in fetched_keys else "on disk")
            w.writerow([k, str(it["issue_date"]), it.get("series", ""), it.get("dept", ""), it.get("label", ""), it["url"], result])

    verdict = "VERIFIED" if not unresolved else "INCOMPLETE"
    print(
        f"  [VERIFY] RESULT {verdict}: portal {summary['portal']} | on disk {int(summary['portal']) - len(unresolved)} | "
        f"filled from portal {len(new_rows)} | still missing {len(unresolved)} | "
        f"Internet Archive files not on the portal list {summary['extras']}."
    )
    for u in unresolved:
        note_missing(str(u.get("fname") or u.get("key")),
                     "Listed on the official site, but it could not be downloaded from there or from Internet Archive",
                     str(u.get("url", "")), str(u.get("issue_date", "")), str(u.get("fname", "")))
    print(f"  [VERIFY] Full report: {report}")
    return summary, new_rows


# ============================================================================
# Stage 3 & Stage 4: Interactive CLI & Execution Dispatcher
# ============================================================================

def dispatch_scraper(
    profile: PortalProfile,
    start_date: dt.date,
    end_date: dt.date,
    out_root: Path,
    legislative_only: bool = True,
    headless: bool = True,
) -> List[Dict[str, str]]:
    print(f"\n{'=' * 72}")
    print(f"  [STAGE 4] Executing Scraper: {profile.name} ({start_date} to {end_date})")
    print(f"{'=' * 72}")

    if profile.key == "gujarat":
        return scrape_gujarat(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "punjab":
        return scrape_punjab(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "hp":
        return scrape_hp(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "kerala":
        return scrape_kerala(start_date, end_date, out_root, legislative_only=legislative_only, headless=headless)
    if profile.key == "uttarakhand":
        return scrape_uttarakhand(start_date, end_date, out_root, legislative_only=legislative_only, headless=headless)
    if profile.key == "jk":
        return scrape_jk(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "lakshadweep":
        return scrape_lakshadweep(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "chandigarh":
        return scrape_chandigarh(start_date, end_date, out_root, legislative_only=legislative_only, headless=headless)
    if profile.key == "up":
        return scrape_up(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "sikkim":
        return scrape_sikkim(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "maharashtra":
        return scrape_maharashtra(start_date, end_date, out_root, legislative_only=legislative_only, headless=headless)
    if profile.key == "assam":
        return scrape_assam(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "ladakh":
        return scrape_ladakh(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "goa":
        return scrape_goa(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "puducherry":
        return scrape_puducherry(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "dnhdd":
        return scrape_dnhdd(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "madhyapradesh":
        return scrape_madhyapradesh(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "tamilnadu":
        return scrape_tamilnadu(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "meghalaya":
        return scrape_meghalaya(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "nagaland":
        return scrape_nagaland(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "andhrapradesh":
        return scrape_andhra(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "bihar":
        return scrape_bihar(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "karnataka":
        return scrape_karnataka(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "haryana":
        return scrape_haryana(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "telangana":
        return scrape_telangana(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "manipur":
        return scrape_manipur(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "mizoram":
        return scrape_mizoram(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "delhi":
        return scrape_delhi(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "central":
        return scrape_central(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "odisha":
        return scrape_odisha(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "jharkhand":
        return scrape_jharkhand(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key == "andaman":
        return scrape_andaman(start_date, end_date, out_root, legislative_only=legislative_only)
    if profile.key in IA_ONLY_REASONS:
        return scrape_ia_only(profile.key, profile.name)
    raise ValueError(f"Unknown portal key: {profile.key}")


def interactive_prompt(default_legislative_only: bool = True) -> Tuple[List[PortalProfile], dt.date, dt.date, bool]:
    print("\n" + "=" * 72)
    print(f"  INDIAN STATE & UT E-GAZETTE UNIFIED SCRAPER PLATFORM ({len(PORTAL_REGISTRY)} PORTALS)")
    print("=" * 72)
    for num, prof in PORTAL_REGISTRY.items():
        print(f"  [{num:>2}] {prof.name:<18} | {prof.archetype}")
    print(f"  [ A] All {len(PORTAL_REGISTRY)} Portals")
    print("=" * 72)

    choice = input(f"\nSelect Gazette (1-{len(PORTAL_REGISTRY)}, comma-separated like 1,8,9,12, or A for All): ").strip().upper()
    selected_profiles: List[PortalProfile] = []
    if choice in ("A", "ALL"):
        selected_profiles = list(PORTAL_REGISTRY.values())
    else:
        for part in choice.split(","):
            p = part.strip()
            if p in PORTAL_REGISTRY:
                selected_profiles.append(PORTAL_REGISTRY[p])
            else:
                for prof in PORTAL_REGISTRY.values():
                    if prof.key == p.lower() or prof.name.lower() == p.lower():
                        selected_profiles.append(prof)
                        break

    if not selected_profiles:
        print("[ERROR] No valid gazette selected. Exiting.")
        sys.exit(1)

    print("\n" + "-" * 72)
    print("  [STAGE 3] Enter Date Range (DD-MM-YYYY, DD/MM/YYYY, or YYYY-MM-DD)")
    print("-" * 72)
    raw_start = input("  Start Date (e.g. 01-01-2026): ").strip() or "01-01-2026"
    raw_end = input("  End Date   (e.g. 24-10-2026): ").strip() or "24-10-2026"
    start_date = parse_user_date(raw_start)
    end_date = parse_user_date(raw_end)
    if end_date < start_date:
        raise ValueError(f"End date ({end_date}) cannot be earlier than start date ({start_date}).")

    print("\n" + "-" * 72)
    print("  [FILTER] Choose Which Notifications to Download:")
    print("    [1] Exclude Name Changes Only (Keep ALL Govt, Departmental & Legislative Notifications)")
    print("    [2] ALL Notifications (Unfiltered — Include Name Changes Too)")
    print("-" * 72)
    default_choice = "1" if default_legislative_only else "2"
    filt_choice = input(f"  Select Filter [1 or 2, default {default_choice}]: ").strip() or default_choice
    legislative_only = filt_choice != "2"

    return selected_profiles, start_date, end_date, legislative_only


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Unified 4-Stage Indian State & UT Gazette Scraper Platform (35 Portals, Legislative & Statutory Filter)"
    )
    parser.add_argument(
        "--state",
        help="State key or number (1-35, gujarat, punjab, hp, kerala, uttarakhand, jk, lakshadweep, chandigarh, up, sikkim, maharashtra, assam, dnhdd, ladakh, goa, puducherry, madhyapradesh, tamilnadu, meghalaya, nagaland, andhrapradesh, bihar, karnataka, haryana, telangana, manipur, mizoram, delhi, odisha, jharkhand, chhattisgarh, andaman, arunachal, rajasthan, tripura, or all)",
    )
    parser.add_argument("--from-date", dest="from_date", help="Start date (DD-MM-YYYY, DD/MM/YYYY, or YYYY-MM-DD)")
    parser.add_argument("--to-date", dest="to_date", help="End date (DD-MM-YYYY, DD/MM/YYYY, or YYYY-MM-DD)")
    parser.add_argument(
        "--output-dir",
        default=str(DEFAULT_OUTPUT_ROOT),
        help=f"Root output folder (default: {DEFAULT_OUTPUT_ROOT})",
    )
    parser.add_argument(
        "--include-all",
        action="store_true",
        help="Disable the legislative filter and download ALL gazettes (including name changes & Part-II)",
    )
    parser.add_argument("--visible", action="store_true", help="Show Chrome window for Selenium scrapers")
    parser.add_argument(
        "--no-ia-fallback",
        action="store_true",
        help="Do not fill failed or missing downloads from Internet Archive",
    )
    parser.add_argument(
        "--no-verify",
        action="store_true",
        help="Skip the check of Internet Archive results against the portal's own list",
    )
    parser.add_argument(
        "--portal-first",
        action="store_true",
        help="Use the portal as the first route even for states that default to Internet Archive first (Uttarakhand)",
    )
    parser.add_argument(
        "--inspect-only",
        action="store_true",
        help="Run Stage 1 & Stage 2 inspection only without downloading files",
    )
    args = parser.parse_args()

    legislative_only = not args.include_all
    out_root = Path(args.output_dir).expanduser()
    out_root.mkdir(parents=True, exist_ok=True)
    csv_index_path = out_root / "gazette_master_index.csv"

    if args.state:
        st = args.state.strip().lower()
        if st == "all":
            profiles = list(PORTAL_REGISTRY.values())
        elif st in PORTAL_REGISTRY:
            profiles = [PORTAL_REGISTRY[st]]
        else:
            profiles = [
                p for p in PORTAL_REGISTRY.values()
                if p.key == st or p.name.lower() == st
            ]
        if not profiles:
            parser.error(f"Unknown --state '{args.state}'.")
        start_date = parse_user_date(args.from_date or "01-01-2026")
        end_date = parse_user_date(args.to_date or "24-10-2026")
    else:
        profiles, start_date, end_date, legislative_only = interactive_prompt(
            default_legislative_only=legislative_only
        )

    total_downloaded = 0
    for prof in profiles:
        inspect_portal(prof, legislative_only=legislative_only)
        if args.inspect_only:
            continue

        FAILURE_COUNTER["count"] = 0
        CURRENT_RUN["state"] = prof.name
        state_folder = IA_SOURCES[prof.key][1] if prof.key in IA_SOURCES else prof.name
        crashed = ""
        ia_covers_all = False
        portal_start = start_date
        ia_first_done = False
        used_ia = False
        if prof.key in IA_FIRST_STATES and prof.key in IA_SOURCES and not args.portal_first and not args.no_ia_fallback:
            print(f"\n  [IA FIRST] {prof.name}: {IA_FIRST_REASONS.get(prof.key, 'the portal is slow')}, so Internet Archive is used first.")
            ia_records = ia_fallback(prof.key, start_date, end_date, out_root, legislative_only=legislative_only)
            append_metadata_csv(csv_index_path, ia_records)
            total_downloaded += len(ia_records)
            used_ia = True
            ia_first_done = bool(IA_LAST_STATS["ok"]) and int(IA_LAST_STATS["items"] or 0) > 0
            if ia_first_done:
                latest = IA_LAST_STATS["max_date"]
                # The portal only covers dates after the newest item Internet Archive holds in this range.
                portal_start = (latest + dt.timedelta(days=1)) if latest else start_date
                if portal_start > end_date:
                    print(f"  [IA FIRST] Internet Archive covers the whole range (latest item {latest}); portal not needed.")
                    ia_covers_all = True
                else:
                    print(f"  [IA FIRST] Internet Archive's latest item is {latest}; portal covers {portal_start} -> {end_date}.")
            else:
                print("  [IA FIRST] Internet Archive gave nothing for this range; using the portal for the full range.")
        records: List[Dict[str, str]] = []
        if not ia_covers_all:
            try:
                records = dispatch_scraper(
                    prof,
                    start_date=portal_start,
                    end_date=end_date,
                    out_root=out_root,
                    legislative_only=legislative_only,
                    headless=not args.visible,
                )
            except Exception as e:
                crashed = f"{type(e).__name__}: {e}"
                print(f"\n  [ERROR] {prof.name} adapter crashed: {crashed}")
                records = []
        append_metadata_csv(csv_index_path, records)
        total_downloaded += len(records)

        failures = FAILURE_COUNTER["count"]
        if not args.no_ia_fallback and not ia_first_done and prof.key in IA_SOURCES and (crashed or failures or not records):
            reason = "adapter crashed" if crashed else (f"{failures} failed download(s)" if failures else "portal returned 0 files")
            print(f"\n  [IA FALLBACK] Triggered for {prof.name}: {reason}.")
            ia_records = ia_fallback(prof.key, start_date, end_date, out_root, legislative_only=legislative_only)
            append_metadata_csv(csv_index_path, ia_records)
            total_downloaded += len(ia_records)
            used_ia = True

        verified = False
        if used_ia and not args.no_verify:
            vsum, vrows = verify_against_portal(prof.key, start_date, end_date, out_root, legislative_only)
            append_metadata_csv(csv_index_path, vrows)
            total_downloaded += len(vrows)
            verified = bool(vsum.get("checked"))
        if used_ia:
            # Internet Archive copies are saved under their own names, so an earlier failure may now be
            # covered. A portal check replaces those entries with its own list of what is still missing.
            failed_msg = "Listed on the official site, but the download failed"
            for r in list(MISSING_ROWS):
                if r["state"] == prof.name and r["problem"] == failed_msg:
                    if verified:
                        MISSING_ROWS.remove(r)
                    else:
                        r["problem"] = failed_msg + "; Internet Archive was also tried, so check whether a copy came from there"

        if crashed:
            note_missing("(whole state)", f"The downloader hit an error on this site ({crashed[:150]}); this state may be incomplete")
        numbering_gaps(state_folder, out_root, start_date, end_date, legislative_only)
        finish_missing_report(out_root, state_folder, start_date, end_date)

    if not args.inspect_only:
        print(f"\n{'=' * 72}")
        print(f"  PLATFORM RUN COMPLETE")
        print(f"  Total new PDFs downloaded : {total_downloaded}")
        print(f"  Output root directory     : {out_root}")
        print(f"  Master CSV index          : {csv_index_path}")
        print(f"{'=' * 72}")


if __name__ == "__main__":
    main()