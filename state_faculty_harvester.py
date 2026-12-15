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
# STATE-WISE FACULTY EMAIL HARVESTER
# Daily Limit: 5,000 MX-Verified Emails -> Auto Mail -> Auto Stop
# ==========================================
DAILY_TARGET_LIMIT = int(os.getenv("DAILY_TARGET_LIMIT", "5000").strip())
MAX_WORKERS = 4
MAX_PAGES_PER_COLLEGE = 18
MAX_RUNTIME_SECONDS = 310 * 60  # Safe cutoff before GitHub Actions 6h limit

HISTORY_FILE = "all_collected_emails_history.txt"
PROGRESS_FILE = "state_progress.json"

INDIAN_STATES = [
    "Andhra Pradesh",
    "Telangana",
    "Tamil Nadu",
    "Karnataka",
    "Kerala",
    "Maharashtra",
    "Gujarat",
    "Rajasthan",
    "Madhya Pradesh",
    "Uttar Pradesh",
    "Bihar",
    "West Bengal",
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
]

SEARCH_TEMPLATES = [
    "{state} engineering colleges list official website",
    "{state} universities and affiliated colleges directory",
    "{state} autonomous engineering degree colleges faculty",
    "{state} government and private colleges contact faculty",
    "{state} technical university affiliated colleges list",
]

FACULTY_KEYWORDS = (
    "faculty", "department", "dept", "staff", "professor", "people",
    "directory", "cse", "ece", "eee", "mech", "civil", "it", "ai",
    "aiml", "ds", "mba", "mca", "pharmacy", "science", "contact", "about"
)

SKIP_DOMAINS = (
    "wikipedia.org", "shiksha.com", "collegedunia.com", "careers360.com",
    "getmyuni.com", "targetstudy.com", "justdial.com", "indiamart.com",
    "facebook.com", "instagram.com", "linkedin.com", "twitter.com", "x.com",
    "youtube.com", "google.com", "duckduckgo.com", "bing.com", "yahoo.com",
    "amazon.in", "flipkart.com", "quora.com", "reddit.com", "aicte-india.org",
    "ugc.ac.in", "nirfindia.org"
)

BLOCKED_PREFIXES = (
    "noreply@", "no-reply@", "webmaster@", "postmaster@", "hostmaster@",
    "abuse@", "privacy@", "security@", "billing@", "sales@", "marketing@",
    "support@", "helpdesk@"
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
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}


def sanitize_state_filename(state_name):
    clean = re.sub(r'[^A-Za-z0-9]+', '_', state_name.strip()).strip('_')
    return f"faculty_leads_{clean}.csv"


def hash_email(email):
    return hashlib.sha256(email.lower().strip().encode("utf-8")).hexdigest()


def load_history():
    if not os.path.exists(HISTORY_FILE):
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
    if os.path.exists(PROGRESS_FILE):
        try:
            with open(PROGRESS_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, dict):
                    return data
        except Exception:
            pass
    return {
        "current_state_index": 0,
        "completed_states": [],
        "visited_domains": [],
    }


def save_progress(progress):
    with file_lock:
        with open(PROGRESS_FILE, "w", encoding="utf-8") as f:
            json.dump(progress, f, indent=2)
            f.flush()


def ensure_state_csv(csv_path):
    if not os.path.exists(csv_path):
        with open(csv_path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(["State", "College / University Domain", "Faculty / Contact Email", "Verification Status", "Source Page URL", "Collected Date"])
            f.flush()


def append_lead_threadsafe(csv_path, row, email_hash):
    with file_lock:
        ensure_state_csv(csv_path)
        with open(csv_path, "a", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(row)
            f.flush()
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
    if email.startswith(BLOCKED_PREFIXES):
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


def is_valid_college_domain(netloc):
    host = netloc.lower().split(":")[0].lstrip("www.")
    if not host or "." not in host:
        return False
    if any(host == d or host.endswith("." + d) for d in SKIP_DOMAINS):
        return False
    # Prefer academic/institutional domains or Indian college domains
    if host.endswith((".ac.in", ".edu.in", ".edu", ".org.in", ".res.in", ".ernet.in", ".in", ".org")):
        return True
    return False


def discover_colleges_for_state(state_name):
    """Uses DuckDuckGo HTML search + directory link harvesting to find official college/university sites for a state."""
    discovered_roots = {}
    session = requests.Session()
    session.headers.update(HEADERS)

    for tmpl in SEARCH_TEMPLATES:
        query = tmpl.format(state=state_name)
        print(f"[SEARCH] Querying: '{query}'", flush=True)
        try:
            resp = session.post(
                "https://html.duckduckgo.com/html/",
                data={"q": query},
                timeout=25,
            )
            if resp.status_code != 200:
                time.sleep(3)
                continue

            soup = BeautifulSoup(resp.text, "html.parser")
            for a in soup.find_all("a", href=True):
                href = a["href"]
                if "uddg=" in href:
                    parsed_qs = urllib.parse.parse_qs(urllib.parse.urlparse(href).query)
                    real_url = parsed_qs.get("uddg", [""])[0]
                else:
                    real_url = href

                if not real_url.startswith(("http://", "https://")):
                    continue

                parsed = urllib.parse.urlparse(real_url)
                host = parsed.netloc.lower().split(":")[0].lstrip("www.")
                if is_valid_college_domain(host):
                    root_url = f"{parsed.scheme}://{parsed.netloc}"
                    discovered_roots[host] = root_url
                elif any(d in host for d in ("wikipedia.org", "aicte-india.org", "nirfindia.org")):
                    # Harvest external official college links listed on Wikipedia/directory pages
                    try:
                        dir_resp = session.get(real_url, timeout=20)
                        if dir_resp.status_code == 200:
                            dir_soup = BeautifulSoup(dir_resp.text, "html.parser")
                            for ext_a in dir_soup.find_all("a", href=True):
                                ext_href = ext_a["href"].strip()
                                if ext_href.startswith(("http://", "https://")):
                                    ep = urllib.parse.urlparse(ext_href)
                                    ehost = ep.netloc.lower().split(":")[0].lstrip("www.")
                                    if is_valid_college_domain(ehost):
                                        discovered_roots[ehost] = f"{ep.scheme}://{ep.netloc}"
                    except Exception:
                        pass

            time.sleep(2.5)
        except Exception as exc:
            print(f"[WARN] Search error for '{query}': {exc}", flush=True)
            time.sleep(3)

    print(f"[DISCOVERY] Found {len(discovered_roots)} candidate college/university domains for {state_name}.", flush=True)
    return discovered_roots


def crawl_college_site(host, root_url):
    """Crawls homepage + internal faculty/department/contact pages on a single college domain."""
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
                resp = s.get(url, timeout=18, allow_redirects=True)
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

                # Collect internal links prioritizing faculty/department pages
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
                        if full_url not in queue and len(queue) < 30:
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
    msg["Subject"] = f"State-Wise Faculty Verified Leads ({ist_now}) - {total_saved} Emails"
    msg["From"] = gmail_user
    msg["To"] = recipient
    body = (
        f"Daily State-Wise Faculty Email Harvest Report ({ist_now}):\n"
        f"Total New MX-Verified Faculty Emails Collected Today: {total_saved} (Target Cap: {DAILY_TARGET_LIMIT})\n\n"
        + "\n".join(summary_lines)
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
        f"[INFO] Starting State-Wise Faculty Harvester | Daily Limit={DAILY_TARGET_LIMIT} | History={len(seen_hashes)} | Completed States={len(completed_states)}",
        flush=True,
    )

    new_hashes = set()
    today_saved = 0
    touched_csvs = []
    summary_lines = []

    start_idx = int(progress.get("current_state_index", 0))
    if start_idx >= len(INDIAN_STATES):
        # Reset cycle once all states are completed
        start_idx = 0
        completed_states.clear()
        visited_domains.clear()

    for idx in range(start_idx, len(INDIAN_STATES)):
        if today_saved >= DAILY_TARGET_LIMIT:
            print(f"[TARGET REACHED] Collected {today_saved}/{DAILY_TARGET_LIMIT} emails today. Stopping cleanly!", flush=True)
            break
        if time.time() - start_time > MAX_RUNTIME_SECONDS:
            print("[INFO] Reached safety runtime cutoff. Wrapping up & sending mail...", flush=True)
            break

        state_name = INDIAN_STATES[idx]
        if state_name in completed_states:
            continue

        state_csv = sanitize_state_filename(state_name)
        ensure_state_csv(state_csv)
        state_saved_today = 0

        print(f"\n================ [STATE {idx + 1}/{len(INDIAN_STATES)}: {state_name} -> {state_csv}] ================", flush=True)
        college_map = discover_colleges_for_state(state_name)
        pending_colleges = [(h, u) for h, u in college_map.items() if h not in visited_domains]
        print(f"[INFO] {state_name}: {len(pending_colleges)} new college domains to crawl.", flush=True)

        # Process colleges in batches so we stop immediately when 5,000 daily limit hits
        batch_size = MAX_WORKERS * 2
        state_finished = True

        for b_start in range(0, len(pending_colleges), batch_size):
            if today_saved >= DAILY_TARGET_LIMIT or (time.time() - start_time > MAX_RUNTIME_SECONDS):
                state_finished = False
                break

            batch = pending_colleges[b_start:b_start + batch_size]
            with ThreadPoolExecutor(max_workers=MAX_WORKERS) as executor:
                futures = [executor.submit(crawl_college_site, h, u) for h, u in batch]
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
                                [state_name, host, em, "Verified MX (Faculty Page)", src_url, ist_date],
                                em_hash,
                            )
                            masked = f"{em[0]}***@{em.split('@')[1]}"
                            print(f"  [+] ({today_saved}/{DAILY_TARGET_LIMIT}) [{state_name}] {masked} ({host})", flush=True)

            # Checkpoint progress after every batch
            progress["current_state_index"] = idx
            progress["visited_domains"] = list(visited_domains)
            progress["completed_states"] = list(completed_states)
            save_progress(progress)

        if state_saved_today > 0:
            summary_lines.append(f"- {state_name} ({state_csv}): {state_saved_today} new verified faculty emails")

        if state_finished and today_saved < DAILY_TARGET_LIMIT:
            completed_states.add(state_name)
            progress["current_state_index"] = idx + 1
            progress["completed_states"] = list(completed_states)
            progress["visited_domains"] = list(visited_domains)
            save_progress(progress)
            print(f"[STATE COMPLETE] Finished {state_name}! Moving to next state...", flush=True)

    return touched_csvs, today_saved, summary_lines


if __name__ == "__main__":
    csvs, total, summary = [], 0, []
    try:
        csvs, total, summary = run_daily_state_harvest()
    finally:
        print(f"[FINAL] Total MX-verified faculty leads collected today: {total}", flush=True)
        send_mail_with_csv(csvs, total, summary)
