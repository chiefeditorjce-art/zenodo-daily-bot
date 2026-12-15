import os
import re
import csv
import json
import time
import hashlib
import threading
import smtplib
import urllib.parse
import requests
import dns.resolver
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage

# ==========================================
# BRAVE-SEARCH-FIRST STATE-WISE ENGINEERING FACULTY HARVESTER
# - Starts from Tamil Nadu (State 1/36) -> moves to next state ONLY after current state is done
# - Primary discovery: Brave Search (paginated results) + Google + OpenAlex + Wikidata + Wikipedia + Bing/DDG fallback
# - Strict junk email prefix block + MX verification + IGNORE_HISTORY=true
# - Stops at 5,000 daily verified emails -> emails state CSV(s) -> resumes next run
# ==========================================
DAILY_TARGET_LIMIT = int(os.getenv("DAILY_TARGET_LIMIT", "5000").strip())
RESET_PROGRESS = os.getenv("RESET_PROGRESS", "true").strip().lower() in ("1", "true", "yes")
IGNORE_HISTORY = os.getenv("IGNORE_HISTORY", "true").strip().lower() in ("1", "true", "yes")
MAX_WORKERS = 4
MAX_PAGES_PER_COLLEGE = 25
MAX_RUNTIME_SECONDS = 310 * 60

HISTORY_FILE = "all_collected_emails_history.txt"
PROGRESS_FILE = "state_progress.json"

ALL_INDIAN_STATES = [
    "Tamil Nadu",
    "Kerala",
    "Karnataka",
    "Maharashtra",
    "Gujarat",
    "Andhra Pradesh",
    "Telangana",
    "Uttar Pradesh",
    "West Bengal",
    "Rajasthan",
    "Madhya Pradesh",
    "Bihar",
    "Odisha",
    "Punjab",
    "Haryana",
    "Jharkhand",
    "Chhattisgarh",
    "Assam",
    "Uttarakhand",
    "Himachal Pradesh",
    "Goa",
    "Delhi",
    "Jammu and Kashmir",
    "Puducherry",
    "Chandigarh",
    "Tripura",
    "Meghalaya",
    "Manipur",
    "Nagaland",
    "Arunachal Pradesh",
    "Mizoram",
    "Sikkim",
    "Andaman and Nicobar Islands",
    "Dadra and Nagar Haveli and Daman and Diu",
    "Ladakh",
    "Lakshadweep",
]

SEARCH_TEMPLATES = [
    "{state} engineering colleges list official website",
    "{state} institute of technology engineering colleges",
    "{state} B.Tech B.E engineering colleges faculty",
    "{state} autonomous engineering colleges directory",
    "{state} polytechnic engineering college contact email",
]

FACULTY_KEYWORDS = (
    "faculty", "department", "dept", "staff", "professor", "people",
    "directory", "cse", "ece", "eee", "mech", "civil", "it", "ai",
    "aiml", "ds", "m.tech", "b.tech", "b.e", "engineering"
)

ENGINEERING_SIGNALS = (
    "engineering", "engg", "technology", "institute of technology",
    "b.tech", "btech", "m.tech", "mtech", "b.e", "polytechnic",
    "iit", "nit", "iiit", "cse", "ece", "eee", "mech", "mechanical",
    "civil", "electronics", "computer science", "information technology"
)

BLOCKED_COLLEGE_SIGNALS = (
    "veterinary", "animal sciences", "tanuvas", "medical", "mbbs", "dental",
    "bds", "pharmacy", "b.pharm", "nursing", "ayurveda", "homeopathy",
    "arts and science", "arts & science", "commerce", "law college", "agriculture"
)

SKIP_DOMAINS = (
    "wikipedia.org", "wikidata.org", "wikimedia.org", "shiksha.com",
    "collegedunia.com", "careers360.com", "getmyuni.com", "targetstudy.com",
    "justdial.com", "indiamart.com", "facebook.com", "instagram.com",
    "linkedin.com", "twitter.com", "x.com", "youtube.com", "google.com",
    "google.co.in", "gstatic.com", "brave.com", "search.brave.com",
    "duckduckgo.com", "bing.com", "yahoo.com", "amazon.in", "flipkart.com",
    "quora.com", "reddit.com", "aicte-india.org", "ugc.ac.in", "nirfindia.org",
    "openalex.org"
)

BLOCKED_PREFIXES = (
    "dean@", "warden@", "wardens@", "alumni@", "alumna@", "alumnus@",
    "admission@", "admissions@", "admit@", "enrollment@", "enrolment@",
    "placement@", "placements@", "tpo@", "trainingandplacement@",
    "account@", "accounts@", "accounting@", "finance@", "fees@", "fee@",
    "bank@", "banking@", "cashier@", "bursar@", "audit@", "tender@", "tenders@",
    "hostel@", "hostels@", "mess@", "canteen@", "transport@", "bus@",
    "library@", "lib@", "sports@", "athletics@", "cultural@", "nss@", "ncc@",
    "principal@", "viceprincipal@", "registrar@", "director@", "chairman@",
    "chancellor@", "vc@", "pro@", "publicrelations@", "media@", "press@",
    "exam@", "exams@", "examination@", "examinations@", "coe@", "result@", "results@",
    "hr@", "humanresources@", "careers@", "career@", "jobs@", "recruitment@",
    "internship@", "internships@", "events@", "event@", "webinar@", "conference@",
    "info@", "contact@", "contacts@", "office@", "admin@", "administration@",
    "enquiry@", "enquiries@", "inquiry@", "inquiries@", "help@", "helpdesk@",
    "support@", "service@", "services@", "feedback@", "grievance@", "antiragging@",
    "noreply@", "no-reply@", "webmaster@", "postmaster@", "hostmaster@",
    "abuse@", "privacy@", "security@", "billing@", "sales@", "marketing@"
)

BLOCKED_LOCAL_WORDS = (
    "dean", "warden", "alumni", "admission", "placement", "account",
    "finance", "bank", "hostel", "transport", "library", "principal",
    "registrar", "director", "chairman", "exam", "hr", "career", "recruit",
    "tender", "mess", "sports", "nss", "ncc", "webmaster", "admin", "office"
)

TYPO_FIXES = {
    "gmial.com": "gmail.com",
    "gamil.com": "gmail.com",
    "gnail.com": "gmail.com",
    "yaho.com": "yahoo.com",
    "yahooo.com": "yahoo.com",
    "hotmal.com": "hotmail.com",
    "outlok.com": "outlook.com",
}

EMAIL_REGEX = re.compile(r'\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b')
FOOTNOTE_PREFIX_RE = re.compile(r'^[0-9¹²³⁴⁵⁶⁷⁸⁹⁰*†‡§]+')
FOOTNOTE_SUFFIX_RE = re.compile(r'[0-9¹²³⁴⁵⁶⁷⁸⁹⁰*†‡§]+$')
VALID_USER_RE = re.compile(r'^[a-z0-9][a-z0-9._%+-]*$')
VALID_DOMAIN_RE = re.compile(r'^[a-z0-9.-]+\.[a-z]{2,}$')

MX_CACHE = {}
mx_lock = threading.Lock()
file_lock = threading.Lock()

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://search.brave.com/",
}


def sanitize_state_filename(state_name):
    clean = re.sub(r'[^A-Za-z0-9]+', '_', state_name.strip()).strip('_')
    return f"faculty_leads_{clean}.csv"


def hash_email(email):
    return hashlib.sha256(email.lower().strip().encode("utf-8")).hexdigest()


def load_history():
    if IGNORE_HISTORY or not os.path.exists(HISTORY_FILE):
        return set()
    seen = set()
    with open(HISTORY_FILE, "r", encoding="utf-8") as f:
        for line in f:
            val = line.strip().lower()
            if not val:
                continue
            seen.add(val if "@" not in val and len(val) == 64 else hash_email(val))
    return seen


def load_progress():
    if not RESET_PROGRESS and os.path.exists(PROGRESS_FILE):
        try:
            with open(PROGRESS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, dict):
                    return data
        except Exception:
            pass
    fresh = {
        "current_state_index": 0,
        "completed_states": [],
        "visited_domains": [],
    }
    save_progress(fresh)
    return fresh


def save_progress(progress):
    with file_lock:
        with open(PROGRESS_FILE, "w", encoding="utf-8") as f:
            json.dump(progress, f, indent=2)
            f.flush()


def ensure_state_csv(csv_path):
    if not os.path.exists(csv_path):
        with open(csv_path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(["State", "Engineering College Domain", "Faculty Email", "Verification Status", "Source Page URL", "Collected Date"])
            f.flush()


def append_lead_threadsafe(csv_path, row, email_hash):
    with file_lock:
        ensure_state_csv(csv_path)
        with open(csv_path, "a", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(row)
            f.flush()
        if not IGNORE_HISTORY:
            with open(HISTORY_FILE, "a", encoding="utf-8") as f:
                f.write(email_hash + "\n")
                f.flush()


def has_valid_mx(domain):
    with mx_lock:
        if domain in MX_CACHE:
            return MX_CACHE[domain]
    try:
        answers = dns.resolver.resolve(domain, "MX", lifetime=4.0)
        valid = len(answers) > 0
    except Exception:
        valid = False
    with mx_lock:
        MX_CACHE[domain] = valid
    return valid


def is_unwanted_faculty_email(email, user_part):
    if email.startswith(BLOCKED_PREFIXES):
        return True
    tokens = [t for t in re.split(r'[._+-]+', user_part) if t]
    if tokens and tokens[0] in BLOCKED_LOCAL_WORDS:
        return True
    if any(tok in ("alumni", "warden", "admissions", "placement", "hostel", "bank", "accounts", "tender") for tok in tokens):
        return True
    return False


def clean_and_verify_email(raw_email):
    email = raw_email.lower().strip()
    if email.count("@") != 1:
        return None
    user_part, domain = email.split("@", 1)

    if not user_part or not VALID_USER_RE.match(user_part):
        return None
    if len(user_part) < 2 and user_part.isdigit():
        return None

    domain = FOOTNOTE_SUFFIX_RE.sub("", domain).strip(".")
    if domain in TYPO_FIXES:
        domain = TYPO_FIXES[domain]

    email = f"{user_part}@{domain}"
    if not VALID_DOMAIN_RE.match(domain):
        return None
    if is_unwanted_faculty_email(email, user_part):
        return None
    if domain.endswith((".png", ".jpg", ".jpeg", ".gif", ".svg", ".pdf", ".doc", ".docx", ".css", ".js")):
        return None
    if not (6 <= len(email) <= 80):
        return None
    if not has_valid_mx(domain):
        return None
    return email


def extract_emails_from_html(html_text, soup):
    found = set()
    candidates = set(EMAIL_REGEX.findall(html_text or ""))

    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if href.lower().startswith("mailto:"):
            addr = href.split(":", 1)[1].split("?", 1)[0].strip()
            if addr:
                candidates.add(addr)

    for raw in candidates:
        cand = raw.lower().strip()
        if "@" not in cand:
            continue
        user_part, domain = cand.split("@", 1)
        clean_user = FOOTNOTE_SUFFIX_RE.sub("", FOOTNOTE_PREFIX_RE.sub("", user_part))
        for opt in ([f"{clean_user}@{domain}", cand] if clean_user else [cand]):
            verified = clean_and_verify_email(opt)
            if verified:
                found.add(verified)
                break
    return found


def is_valid_engineering_college_domain(netloc, context_hint=""):
    host = netloc.lower().split(":")[0].lstrip("www.")
    if not host or "." not in host:
        return False
    if any(host == d or host.endswith("." + d) for d in SKIP_DOMAINS):
        return False

    combined = f"{host} {context_hint}".lower()
    if any(bad in combined for bad in BLOCKED_COLLEGE_SIGNALS):
        return False

    if any(eng in combined for eng in ENGINEERING_SIGNALS):
        return True

    return host.endswith((".ac.in", ".edu.in", ".edu"))


def _unwrap_search_target(raw_href):
    href = (raw_href or "").strip()
    if not href:
        return ""
    if "/url?" in href or "url?q=" in href:
        qs = urllib.parse.parse_qs(urllib.parse.urlparse(href).query)
        target = (qs.get("q") or qs.get("url") or [""])[0]
        if target:
            return target
    if "uddg=" in href:
        qs = urllib.parse.parse_qs(urllib.parse.urlparse(href).query)
        target = (qs.get("uddg") or [""])[0]
        if target:
            return target
    return href


def discover_via_brave(state_name, session):
    """Queries Brave Search (search.brave.com) across result pages for engineering college domains."""
    found = {}
    rate_limited = False

    for tmpl in SEARCH_TEMPLATES:
        if rate_limited:
            break
        query = tmpl.format(state=state_name)
        print(f"[BRAVE] Searching: '{query}'", flush=True)

        for page_num in (0, 1, 2):
            try:
                resp = session.get(
                    "https://search.brave.com/search",
                    params={"q": query, "offset": str(page_num * 10), "source": "web"},
                    timeout=14,
                )
                body_lower = resp.text.lower()
                if resp.status_code in (429, 503) or "captcha" in body_lower or "too many requests" in body_lower:
                    print("[BRAVE] Rate-limit / challenge detected; moving to fallback sources.", flush=True)
                    rate_limited = True
                    break
                if resp.status_code != 200:
                    break

                soup = BeautifulSoup(resp.text, "html.parser")
                page_added = 0
                for a in soup.find_all("a", href=True):
                    target = _unwrap_search_target(a["href"])
                    if not target.startswith(("http://", "https://")):
                        continue
                    parsed = urllib.parse.urlparse(target)
                    host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    label = a.get_text(" ", strip=True)
                    if is_valid_engineering_college_domain(host, f"{label} {target}"):
                        root_url = f"{parsed.scheme}://{parsed.netloc}"
                        if host not in found:
                            found[host] = root_url
                            page_added += 1

                if page_added == 0 and page_num > 0:
                    break
                time.sleep(1.4)
            except Exception as exc:
                print(f"[BRAVE-WARN] '{query}' (page={page_num}): {exc}", flush=True)
                break

    print(f"[BRAVE] Found {len(found)} engineering college domains for {state_name}.", flush=True)
    return found


def discover_via_google(state_name, session):
    found = {}
    blocked = False
    for tmpl in SEARCH_TEMPLATES:
        if blocked:
            break
        query = tmpl.format(state=state_name)
        for start_offset in (0, 10):
            try:
                resp = session.get(
                    "https://www.google.com/search",
                    params={"q": query, "num": "10", "start": str(start_offset), "hl": "en"},
                    timeout=12,
                )
                body_lower = resp.text.lower()
                if resp.status_code in (429, 503) or "sorry/index" in body_lower or "unusual traffic" in body_lower:
                    blocked = True
                    break
                if resp.status_code != 200:
                    break
                soup = BeautifulSoup(resp.text, "html.parser")
                for a in soup.find_all("a", href=True):
                    target = _unwrap_search_target(a["href"])
                    if not target.startswith(("http://", "https://")):
                        continue
                    parsed = urllib.parse.urlparse(target)
                    host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    label = a.get_text(" ", strip=True)
                    if is_valid_engineering_college_domain(host, f"{label} {target}"):
                        found[host] = f"{parsed.scheme}://{parsed.netloc}"
                time.sleep(1.2)
            except Exception:
                break
    print(f"[GOOGLE] Found {len(found)} engineering college domains for {state_name}.", flush=True)
    return found


def discover_via_openalex(state_name, session):
    found = {}
    search_terms = [
        f"{state_name} engineering",
        f"{state_name} technology",
        f"{state_name} institute",
        f"{state_name} college",
        f"{state_name} university",
        state_name,
    ]
    for term in search_terms:
        for page in range(1, 8):
            try:
                resp = session.get(
                    "https://api.openalex.org/institutions",
                    params={
                        "search": term,
                        "per-page": 200,
                        "page": page,
                    },
                    timeout=20,
                )
                if resp.status_code != 200:
                    break
                results = resp.json().get("results") or []
                if not results:
                    break
                for item in results:
                    name = item.get("display_name") or ""
                    country = (item.get("country_code") or "").upper()
                    hp = (item.get("homepage_url") or "").strip()
                    if country and country != "IN":
                        continue
                    if hp.startswith(("http://", "https://")):
                        parsed = urllib.parse.urlparse(hp)
                        host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                        if is_valid_engineering_college_domain(host, f"{name} {state_name}"):
                            found[host] = f"{parsed.scheme}://{parsed.netloc}"
                time.sleep(0.25)
            except Exception:
                break
    print(f"[OPENALEX] Found {len(found)} engineering college domains for {state_name}.", flush=True)
    return found


def discover_via_wikidata(state_name, session):
    found = {}
    escaped_state = state_name.replace('"', '\\"')
    sparql = f"""
    SELECT DISTINCT ?item ?itemLabel ?website WHERE {{
      ?item wdt:P17 wd:Q668;
            wdt:P856 ?website.
      ?item rdfs:label ?itemLabel.
      FILTER(LANG(?itemLabel) = "en")
      FILTER(CONTAINS(LCASE(?itemLabel), LCASE("{escaped_state}")) || EXISTS {{
        ?item wdt:P131* ?loc.
        ?loc rdfs:label ?locLabel.
        FILTER(LANG(?locLabel) = "en" && CONTAINS(LCASE(?locLabel), LCASE("{escaped_state}")))
      }})
    }}
    LIMIT 500
    """
    try:
        resp = session.get(
            "https://query.wikidata.org/sparql",
            params={"query": sparql, "format": "json"},
            headers={"Accept": "application/sparql-results+json", "User-Agent": "Mozilla/5.0 FacultyHarvester/1.0"},
            timeout=25,
        )
        if resp.status_code == 200:
            bindings = resp.json().get("results", {}).get("bindings", [])
            for row in bindings:
                label = row.get("itemLabel", {}).get("value") or ""
                ws = (row.get("website", {}).get("value") or "").strip()
                if ws.startswith(("http://", "https://")):
                    parsed = urllib.parse.urlparse(ws)
                    host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    if is_valid_engineering_college_domain(host, label):
                        found[host] = f"{parsed.scheme}://{parsed.netloc}"
    except Exception:
        pass
    print(f"[WIKIDATA] Found {len(found)} engineering college domains for {state_name}.", flush=True)
    return found


def discover_via_wikipedia_lists(state_name, session):
    found = {}
    slug_state = urllib.parse.quote(state_name.replace(" ", "_"))
    candidate_wiki_urls = [
        f"https://en.wikipedia.org/wiki/List_of_engineering_colleges_in_{slug_state}",
        f"https://en.wikipedia.org/wiki/List_of_institutions_of_higher_education_in_{slug_state}",
    ]
    for wurl in candidate_wiki_urls:
        try:
            resp = session.get(wurl, timeout=18)
            if resp.status_code != 200:
                continue
            soup = BeautifulSoup(resp.text, "html.parser")
            for a in soup.find_all("a", href=True):
                href = a["href"].strip()
                label = a.get_text(" ", strip=True)
                if href.startswith(("http://", "https://")):
                    parsed = urllib.parse.urlparse(href)
                    host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    if is_valid_engineering_college_domain(host, f"{label} {href}"):
                        found[host] = f"{parsed.scheme}://{parsed.netloc}"
        except Exception:
            continue
    print(f"[WIKIPEDIA-LISTS] Found {len(found)} engineering college domains for {state_name}.", flush=True)
    return found


def discover_via_search_fallback(state_name, session):
    found = {}
    for tmpl in SEARCH_TEMPLATES:
        query = tmpl.format(state=state_name)
        got_html = ""
        try:
            r1 = session.get("https://lite.duckduckgo.com/lite/", params={"q": query}, timeout=12)
            if r1.status_code == 200 and "result-link" in r1.text:
                got_html = r1.text
        except Exception:
            pass

        if not got_html:
            try:
                r2 = session.get("https://www.bing.com/search", params={"q": query, "count": 30}, timeout=12)
                if r2.status_code == 200:
                    got_html = r2.text
            except Exception:
                pass

        if got_html:
            soup = BeautifulSoup(got_html, "html.parser")
            for a in soup.find_all("a", href=True):
                real_url = _unwrap_search_target(a["href"])
                label = a.get_text(" ", strip=True)
                if real_url.startswith(("http://", "https://")):
                    parsed = urllib.parse.urlparse(real_url)
                    host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    if is_valid_engineering_college_domain(host, f"{label} {real_url}"):
                        found[host] = f"{parsed.scheme}://{parsed.netloc}"
        time.sleep(1.0)
    return found


def discover_engineering_colleges_for_state(state_name):
    session = requests.Session()
    session.headers.update(HEADERS)

    discovered_roots = {}
    discovered_roots.update(discover_via_brave(state_name, session))
    discovered_roots.update(discover_via_google(state_name, session))
    discovered_roots.update(discover_via_openalex(state_name, session))
    discovered_roots.update(discover_via_wikidata(state_name, session))
    discovered_roots.update(discover_via_wikipedia_lists(state_name, session))
    discovered_roots.update(discover_via_search_fallback(state_name, session))

    print(f"[DISCOVERY] Total {len(discovered_roots)} engineering college domains for {state_name}.", flush=True)
    return discovered_roots


def crawl_engineering_site(host, root_url):
    results = []
    visited_urls = set()
    queue = [root_url]
    priority_queue = []

    with requests.Session() as s:
        s.headers.update(HEADERS)

        while (priority_queue or queue) and len(visited_urls) < MAX_PAGES_PER_COLLEGE:
            url = priority_queue.pop(0) if priority_queue else queue.pop(0)
            if url in visited_urls:
                continue
            visited_urls.add(url)

            try:
                resp = s.get(url, timeout=12, allow_redirects=True)
                if resp.status_code != 200:
                    continue
                ctype = resp.headers.get("Content-Type", "").lower()
                if "text/html" not in ctype:
                    continue

                html = resp.text
                soup = BeautifulSoup(html, "html.parser")
                emails = extract_emails_from_html(html, soup)
                for em in emails:
                    results.append((em, url))

                for a in soup.find_all("a", href=True):
                    href = a["href"].strip()
                    if not href or href.startswith(("#", "javascript:", "mailto:", "tel:")):
                        continue
                    full_url = urllib.parse.urljoin(url, href).split("#")[0]
                    parsed = urllib.parse.urlparse(full_url)
                    link_host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                    if link_host != host:
                        continue
                    if full_url.lower().endswith((".pdf", ".jpg", ".png", ".zip", ".doc", ".docx", ".xls", ".xlsx")):
                        continue
                    if full_url in visited_urls:
                        continue

                    combined_hint = (full_url + " " + a.get_text(" ", strip=True)).lower()
                    if any(k in combined_hint for k in FACULTY_KEYWORDS):
                        if full_url not in priority_queue:
                            priority_queue.append(full_url)
                    else:
                        if full_url not in queue and len(queue) < 35:
                            queue.append(full_url)
            except Exception:
                continue

    return host, results


def send_mail_with_csvs(csv_files, total_saved, summary_lines):
    gmail_user = os.getenv("GMAIL_USER", "").strip()
    gmail_pass = os.getenv("GMAIL_APP_PASSWORD", "").strip()
    recipient = os.getenv("RECIPIENT_EMAIL", "").strip() or gmail_user

    if not gmail_user or not gmail_pass:
        print(f"[INFO] Gmail credentials not set. Saved {total_saved} emails in local CSVs: {csv_files}", flush=True)
        return

    ist_now = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime("%Y-%m-%d")
    msg = EmailMessage()
    msg["Subject"] = f"Engineering Faculty Verified Leads ({ist_now}) - {total_saved} Emails"
    msg["From"] = gmail_user
    msg["To"] = recipient
    body = (
        f"Daily Engineering College Faculty Harvest Report ({ist_now}):\n"
        f"Total MX-Verified Faculty Emails Collected Today: {total_saved} (Target Cap: {DAILY_TARGET_LIMIT})\n"
        f"Ignore Past History Mode: {IGNORE_HISTORY}\n\n"
        + ("\n".join(summary_lines) if summary_lines else "No new faculty emails found in this run.")
    )
    msg.set_content(body)

    attached = 0
    for path in csv_files:
        if os.path.exists(path):
            with open(path, "rb") as f:
                msg.add_attachment(f.read(), maintype="text", subtype="csv", filename=os.path.basename(path))
                attached += 1

    if attached == 0:
        print("[INFO] No new CSV files to attach today.", flush=True)
        return

    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as smtp:
        smtp.login(gmail_user, gmail_pass)
        smtp.send_message(msg)
    print(f"[SUCCESS] Mailed {attached} state CSV file(s) ({total_saved} verified leads) to {recipient}", flush=True)


def run_daily_state_harvest():
    start_time = time.time()
    ist_date = datetime.now(timezone(timedelta(hours=5, minutes=30))).strftime("%Y-%m-%d")
    seen_hashes = load_history()
    progress = load_progress()
    visited_domains = set(progress.get("visited_domains", []))
    completed_states = set(progress.get("completed_states", []))

    print(
        f"[INFO] Starting Brave-First State Engineering Harvester | States={len(ALL_INDIAN_STATES)} | Daily Limit={DAILY_TARGET_LIMIT} | IgnoreHistory={IGNORE_HISTORY}",
        flush=True,
    )

    new_hashes = set()
    today_saved = 0
    touched_csvs = []
    summary_lines = []

    start_idx = int(progress.get("current_state_index", 0))
    if start_idx >= len(ALL_INDIAN_STATES):
        start_idx = 0
        completed_states.clear()
        visited_domains.clear()

    for idx in range(start_idx, len(ALL_INDIAN_STATES)):
        if today_saved >= DAILY_TARGET_LIMIT:
            print(f"[TARGET REACHED] Collected {today_saved}/{DAILY_TARGET_LIMIT} faculty emails today. Stopping cleanly!", flush=True)
            break
        if time.time() - start_time > MAX_RUNTIME_SECONDS:
            print("[INFO] Reached safety runtime cutoff. Wrapping up & sending mail...", flush=True)
            break

        state_name = ALL_INDIAN_STATES[idx]
        if state_name in completed_states:
            continue

        state_csv = sanitize_state_filename(state_name)
        state_saved_today = 0

        print(f"\n================ [STATE {idx + 1}/{len(ALL_INDIAN_STATES)}: {state_name} -> {state_csv}] ================", flush=True)
        college_map = discover_engineering_colleges_for_state(state_name)
        pending_colleges = [(h, u) for h, u in college_map.items() if h not in visited_domains]
        print(f"[INFO] {state_name}: {len(pending_colleges)} pending engineering college domains to crawl.", flush=True)

        progress["current_state_index"] = idx
        save_progress(progress)

        if not pending_colleges:
            print(f"[INFO] No new domains found for {state_name} right now; keeping {state_name} open for future runs.", flush=True)
            continue

        ensure_state_csv(state_csv)
        batch_size = MAX_WORKERS * 2
        state_finished = True

        for b_start in range(0, len(pending_colleges), batch_size):
            if today_saved >= DAILY_TARGET_LIMIT or (time.time() - start_time > MAX_RUNTIME_SECONDS):
                state_finished = False
                break

            batch = pending_colleges[b_start:b_start + batch_size]
            with ThreadPoolExecutor(max_workers=MAX_WORKERS) as executor:
                futures = [executor.submit(crawl_engineering_site, h, u) for h, u in batch]
                for fut in as_completed(futures):
                    host, found_pairs = fut.result()
                    visited_domains.add(host)

                    for em, src_url in found_pairs:
                        if today_saved >= DAILY_TARGET_LIMIT:
                            state_finished = False
                            break
                        em_hash = hash_email(em)
                        if em_hash not in seen_hashes and em_hash not in new_hashes:
                            new_hashes.add(em_hash)
                            today_saved += 1
                            state_saved_today += 1
                            if state_csv not in touched_csvs:
                                touched_csvs.append(state_csv)
                            append_lead_threadsafe(
                                state_csv,
                                [state_name, host, em, "Verified MX (Engineering Faculty)", src_url, ist_date],
                                em_hash,
                            )
                            masked = f"{em[0]}***@{em.split('@')[1]}"
                            print(f"  [+] ({today_saved}/{DAILY_TARGET_LIMIT}) [{state_name}] {masked} ({host})", flush=True)

            progress["current_state_index"] = idx
            progress["visited_domains"] = list(visited_domains)
            progress["completed_states"] = list(completed_states)
            save_progress(progress)

        if state_saved_today > 0:
            summary_lines.append(f"- {state_name} ({state_csv}): {state_saved_today} new verified faculty emails")

        if state_finished and today_saved < DAILY_TARGET_LIMIT and (time.time() - start_time <= MAX_RUNTIME_SECONDS):
            completed_states.add(state_name)
            progress["current_state_index"] = idx + 1
            progress["completed_states"] = list(completed_states)
            progress["visited_domains"] = list(visited_domains)
            save_progress(progress)
            print(f"[STATE COMPLETE] All engineering colleges crawled for {state_name}! Moving to next state...", flush=True)
        else:
            print(f"[STATE IN PROGRESS] Stopping run on {state_name}; next run will continue remaining colleges of {state_name}.", flush=True)
            break

    return touched_csvs, today_saved, summary_lines


if __name__ == "__main__":
    csvs, total, summary = [], 0, []
    try:
        csvs, total, summary = run_daily_state_harvest()
    finally:
        print(f"[FINAL] Total MX-verified faculty leads collected today: {total}", flush=True)
        send_mail_with_csvs(csvs, total, summary)
