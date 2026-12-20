import os
import re
import io
import csv
import time
import hashlib
import threading
import smtplib
import requests
import dns.resolver
import pymupdf as fitz
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage

try:
    fitz.TOOLS.mupdf_display_errors(False)
except Exception:
    pass

IST = timezone(timedelta(hours=5, minutes=30))
now_ist = datetime.now(IST)
target_date = (now_ist - timedelta(days=1)).strftime("%Y-%m-%d")

ZENODO_TOKEN = os.getenv("ZENODO_TOKEN", "").strip()
PAGE_SIZE = 100 if ZENODO_TOKEN else 25
MAX_WORKERS = 3
START_PAGE = int(os.getenv("ZENODO_START_PAGE", "1").strip())
IGNORE_HISTORY = False
MAX_API_RECORDS = 10000
MAX_FULL_PDF_BYTES = 15 * 1024 * 1024

print(
    f"[INFO] Starting PDF-Only Zenodo Scraper + MX Verifier (size={PAGE_SIZE}, workers={MAX_WORKERS}, start_page={START_PAGE}, ignore_history={IGNORE_HISTORY}) for date: {target_date}",
    flush=True,
)

HISTORY_FILE = "all_collected_emails_history.txt"
AFF_HISTORY_FILE = "seen_affiliations_history.txt"
OUTPUT_CSV = f"zenodo_leads_{target_date}.csv"
AFFILIATIONS_CSV = f"zenodo_affiliations_{target_date}.csv"
MAX_RUNTIME_SECONDS = 300 * 60  # 5 hours safe cutoff before GitHub's 6h runner limit

BLOCKED_PREFIXES = (
    "publish@", "editor@", "publisher@", "journal@", "contact@",
    "submission@", "submissions@", "admin@", "info@", "support@",
    "noreply@", "no-reply@", "office@", "editorial@", "postmaster@",
    "webmaster@", "hostmaster@", "abuse@", "helpdesk@", "help@",
    "sales@", "marketing@", "billing@", "privacy@", "security@",
    "enquiries@", "enquiry@", "feedback@", "service@", "services@"
)
BLOCKED_DOMAINS = (
    "zenodo.org", "doi.org", "creativecommons.org", "example.com",
    "github.com", "orcid.org", "crossref.org", "mailinator.com",
    "tempmail.com", "10minutemail.com", "guerrillamail.com", "yopmail.com"
)
TYPO_FIXES = {
    "gmial.com": "gmail.com",
    "gamil.com": "gmail.com",
    "gnail.com": "gmail.com",
    "yaho.com": "yahoo.com",
    "yahooo.com": "yahoo.com",
    "hotmal.com": "hotmail.com",
    "outlok.com": "outlook.com"
}
EMAIL_REGEX = re.compile(r'\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b')
FOOTNOTE_PREFIX_RE = re.compile(r'^[0-9¹²³⁴⁵⁶⁷⁸⁹⁰*†‡§]+')
FOOTNOTE_SUFFIX_RE = re.compile(r'[0-9¹²³⁴⁵⁶⁷⁸⁹⁰*†‡§]+$')
VALID_USER_RE = re.compile(r'^[a-z0-9][a-z0-9._%+-]*$')
VALID_DOMAIN_RE = re.compile(r'^[a-z0-9.-]+\.[a-z]{2,}$')

AFF_PATTERN = re.compile(
    r'\b(?:[A-Z][A-Za-z&.,\'-]+\s+){0,4}'
    r'(?:University|Institute of Technology|College of Engineering|School of Engineering|Polytechnic|Academy)\b'
    r'(?:\s+(?:of|for)\s+[A-Za-z&.,\'-]+){0,4}'
)
COUNTRY_HINTS = {
    "india": "India", "anna university": "India", "iit ": "India", "nit ": "India",
    "united states": "United States", "usa": "United States", "mit": "United States",
    "united kingdom": "United Kingdom", "uk": "United Kingdom",
    "germany": "Germany", "canada": "Canada", "australia": "Australia",
    "japan": "Japan", "china": "China", "france": "France",
}

MX_CACHE = {}
mx_lock = threading.Lock()
file_lock = threading.Lock()


def hash_value(val):
    return hashlib.sha256(val.lower().strip().encode("utf-8")).hexdigest()


def hash_email(email):
    return hash_value(email)


def build_headers():
    headers = {
        "User-Agent": "AcademicResearchHarvester/1.0 (mailto:research@example.org)",
        "Accept": "application/json"
    }
    if ZENODO_TOKEN:
        headers["Authorization"] = f"Bearer {ZENODO_TOKEN}"
        print("[INFO] Using ZENODO_TOKEN (authenticated mode).", flush=True)
    else:
        print("[WARN] No ZENODO_TOKEN found; running in guest mode.", flush=True)
    return headers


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


def load_aff_history():
    if IGNORE_HISTORY or not os.path.exists(AFF_HISTORY_FILE):
        return set()
    with open(AFF_HISTORY_FILE, "r", encoding="utf-8") as f:
        return {line.strip() for line in f if line.strip()}


def normalize_aff_key(name):
    s = re.sub(r'\s+', ' ', (name or '').strip().lower())
    return re.sub(r'[^a-z0-9 ]+', '', s).strip()


def extract_affiliation_and_country(meta, pdf_text=""):
    affiliations = []
    countries = []

    for creator in meta.get("creators") or []:
        aff = (creator.get("affiliation") or "").strip()
        if aff:
            affiliations.append(aff)
        cc = (creator.get("country") or "").strip()
        if cc:
            countries.append(cc)

    if not affiliations:
        combined = f"{meta.get('title', '')}\n{meta.get('description', '')}\n{pdf_text[:4000]}"
        for m in AFF_PATTERN.findall(combined):
            clean = re.sub(r'\s+', ' ', m).strip(" ,.-")
            if len(clean) >= 8:
                affiliations.append(clean)
                break

    affiliation = affiliations[0] if affiliations else ""
    country = countries[0] if countries else ""
    if not country:
        haystack = f"{affiliation} {pdf_text[:2000]}".lower()
        for hint, cname in COUNTRY_HINTS.items():
            if hint in haystack:
                country = cname
                break

    return affiliation, country


def append_lead_threadsafe(row, email_hash):
    with file_lock:
        with open(OUTPUT_CSV, "a", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(row)
            f.flush()
        with open(HISTORY_FILE, "a", encoding="utf-8") as f:
            f.write(email_hash + "\n")
            f.flush()


def append_affiliation_threadsafe(row, aff_hash):
    with file_lock:
        with open(AFFILIATIONS_CSV, "a", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(row)
            f.flush()
        with open(AFF_HISTORY_FILE, "a", encoding="utf-8") as f:
            f.write(aff_hash + "\n")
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
    if domain in BLOCKED_DOMAINS or domain.endswith((".png", ".jpg", ".pdf", ".doc", ".docx")):
        return None
    if not (6 <= len(email) <= 80):
        return None
    if not has_valid_mx(domain):
        return None
    return email


def extract_emails_from_text(text):
    found = set()
    if not text:
        return found
    for raw in EMAIL_REGEX.findall(text):
        candidate = raw.lower().strip()
        if "@" not in candidate:
            continue
        user_part, domain = candidate.split("@", 1)
        clean_user = FOOTNOTE_SUFFIX_RE.sub("", FOOTNOTE_PREFIX_RE.sub("", user_part))
        options = []
        if clean_user:
            options.append(f"{clean_user}@{domain}")
        if user_part:
            options.append(candidate)

        for option in options:
            verified = clean_and_verify_email(option)
            if verified:
                found.add(verified)
                break
    return found


def extract_pdf_emails_and_text(pdf_bytes):
    found = set()
    snippets = []
    try:
        if b"%PDF" in pdf_bytes[:1024]:
            doc = fitz.open(stream=io.BytesIO(pdf_bytes), filetype="pdf")
            total_pages = len(doc)
            if total_pages > 0:
                pages = {0, 1, max(0, total_pages - 2), total_pages - 1}
                for p in sorted(pages):
                    if 0 <= p < total_pages:
                        text = doc[p].get_text("text")
                        if p in (0, 1):
                            snippets.append(text)
                        found.update(extract_emails_from_text(text))
            doc.close()
    except Exception:
        pass
    return found, "\n".join(snippets)


def gentle_get(session, url, params=None, timeout=35, stream=False):
    for attempt in range(4):
        try:
            resp = session.get(url, params=params, timeout=timeout, stream=stream)
            if resp.status_code == 429:
                resp.close()
                try:
                    raw_wait = int(float(resp.headers.get("Retry-After", 15)))
                except Exception:
                    raw_wait = 15
                wait_sec = max(15, raw_wait) + (attempt * 10)
                print(f"[RATE-LIMIT 429] Cooling down {wait_sec}s before retrying...", flush=True)
                time.sleep(wait_sec)
                continue
            return resp
        except requests.RequestException:
            time.sleep(3)
    return None


def download_pdf_smart(session, pdf_link):
    resp = gentle_get(session, pdf_link, timeout=35, stream=True)
    if resp is None or resp.status_code != 200:
        return b""
    buf = io.BytesIO()
    try:
        for chunk in resp.iter_content(chunk_size=65536):
            if chunk:
                buf.write(chunk)
                if buf.tell() >= MAX_FULL_PDF_BYTES:
                    break
    finally:
        resp.close()
    return buf.getvalue()


def process_single_record(headers, item):
    rec_id = str(item.get("id", ""))
    meta = item.get("metadata", {})
    title = meta.get("title", "No Title")[:100]
    files = item.get("files", [])
    pdf_link = next((f["links"]["self"] for f in files if f.get("key", "").lower().endswith(".pdf")), None)

    if not pdf_link and files:
        first_pdf = next((f.get("key") for f in files if f.get("key", "").lower().endswith(".pdf")), None)
        if first_pdf:
            pdf_link = f"https://zenodo.org/records/{rec_id}/files/{first_pdf}"

    if not pdf_link:
        return [], "", ""

    time.sleep(0.25)
    with requests.Session() as s:
        s.headers.update(headers)
        pdf_bytes = download_pdf_smart(s, pdf_link)
        if pdf_bytes:
            emails, pdf_snippet = extract_pdf_emails_and_text(pdf_bytes)
            affiliation, country = extract_affiliation_and_country(meta, pdf_snippet)
            leads = [(em, affiliation, country, title, pdf_link) for em in emails]
            return leads, affiliation, country
    return [], "", ""


def run_query_slice(session, headers, base_api, query, label, date_str, seen_hashes, new_hashes, seen_aff_hashes, new_aff_hashes, seen_record_ids, start_time, saved_count, aff_saved_count, start_pg=1):
    probe_params = {
        "q": query,
        "access_status": "open",
        "resource_type": "publication",
        "file_type": "pdf",
        "sort": "newest",
        "size": PAGE_SIZE,
        "page": 1
    }
    probe_resp = gentle_get(session, base_api, params=probe_params, timeout=35)
    if probe_resp is None or probe_resp.status_code != 200:
        print(f"[ERROR] Could not fetch total count for {label}.", flush=True)
        return saved_count, aff_saved_count

    total_hits = probe_resp.json().get("hits", {}).get("total", 0)
    usable_hits = min(total_hits, MAX_API_RECORDS)
    total_pages = max(1, (usable_hits + PAGE_SIZE - 1) // PAGE_SIZE)
    effective_start = max(1, min(start_pg, total_pages))
    print(f"[INFO] {label}: {total_hits} papers ({total_pages} pages at size={PAGE_SIZE}), starting at page {effective_start}.", flush=True)

    if total_hits == 0:
        return saved_count, aff_saved_count

    for pg in range(effective_start, total_pages + 1):
        if time.time() - start_time > MAX_RUNTIME_SECONDS:
            print("[INFO] Reached safety runtime cutoff. Wrapping up & emailing CSVs...", flush=True)
            break

        params = {
            "q": query,
            "access_status": "open",
            "resource_type": "publication",
            "file_type": "pdf",
            "sort": "newest",
            "size": PAGE_SIZE,
            "page": pg
        }
        resp = probe_resp if pg == 1 else gentle_get(session, base_api, params=params, timeout=35)
        if resp is None or resp.status_code != 200:
            print(f"[WARN] Page {pg} fetch issue; retrying once after 10s...", flush=True)
            time.sleep(10)
            resp = gentle_get(session, base_api, params=params, timeout=35)
        if resp is None or resp.status_code != 200:
            print(f"[WARN] Stopping {label} at Page {pg}", flush=True)
            break

        hits = resp.json().get("hits", {}).get("hits", [])
        print(f"[{label} | Page {pg}/{total_pages}] Scanning {len(hits)} PDFs... (Emails: {saved_count} | Affiliations: {aff_saved_count})", flush=True)
        if not hits:
            break

        batch_items = []
        for item in hits:
            rec_id = str(item.get("id", ""))
            if rec_id and rec_id not in seen_record_ids:
                seen_record_ids.add(rec_id)
                batch_items.append(item)

        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as executor:
            futures = [executor.submit(process_single_record, headers, item) for item in batch_items]
            for fut in as_completed(futures):
                leads, affiliation, country = fut.result()

                aff_key = normalize_aff_key(affiliation)
                if aff_key:
                    aff_hash = hash_value(aff_key)
                    if aff_hash not in seen_aff_hashes and aff_hash not in new_aff_hashes:
                        new_aff_hashes.add(aff_hash)
                        aff_saved_count += 1
                        append_affiliation_threadsafe(
                            [affiliation, country, date_str, leads[0][3] if leads else "", leads[0][4] if leads else ""],
                            aff_hash,
                        )

                for em, aff_val, ctry_val, title, pdf_link in leads:
                    em_hash = hash_email(em)
                    if em_hash not in seen_hashes and em_hash not in new_hashes:
                        new_hashes.add(em_hash)
                        saved_count += 1
                        append_lead_threadsafe(
                            [em, aff_val or affiliation, ctry_val or country, "Verified MX (PDF)", date_str, title, pdf_link],
                            em_hash,
                        )
                        masked = f"{em[0]}***@{em.split('@')[1]}"
                        print(f"  [+] ({saved_count}) {masked} [Verified MX]", flush=True)

        time.sleep(0.3)

    return saved_count, aff_saved_count


def harvest_zenodo_fast(date_str):
    start_time = time.time()
    seen_hashes = load_history()
    seen_aff_hashes = load_aff_history()
    print(f"[INFO] Loaded {len(seen_hashes)} existing email hashes & {len(seen_aff_hashes)} affiliation hashes.", flush=True)

    with open(OUTPUT_CSV, "w", newline="", encoding="utf-8-sig") as f:
        csv.writer(f).writerow(
            ["Author Email", "Affiliation", "Country", "Verification Status", "Publication Date", "Title", "PDF URL"]
        )
    with open(AFFILIATIONS_CSV, "w", newline="", encoding="utf-8-sig") as f:
        csv.writer(f).writerow(
            ["Affiliation", "Country", "Publication Date", "Title", "PDF URL"]
        )

    headers = build_headers()
    session = requests.Session()
    session.headers.update(headers)

    base_api = "https://zenodo.org/api/records"
    full_query = f"metadata.publication_date:[{date_str} TO {date_str}]"

    check_resp = gentle_get(session, base_api, params={
        "q": full_query, "access_status": "open", "resource_type": "publication",
        "file_type": "pdf", "size": 1, "page": 1
    }, timeout=35)

    total_daily = 0
    if check_resp is not None and check_resp.status_code == 200:
        total_daily = check_resp.json().get("hits", {}).get("total", 0)
    print(f"[INFO] Total daily papers for {date_str}: {total_daily}", flush=True)

    new_hashes = set()
    new_aff_hashes = set()
    seen_record_ids = set()
    saved_count = 0
    aff_saved_count = 0

    if total_daily > MAX_API_RECORDS:
        print("[INFO] Volume > 10,000! Splitting into two 12-hour UTC slices for complete coverage.", flush=True)
        slices = [
            ("Slice-1 (00:00-11:59 UTC)", f"metadata.publication_date:[{date_str} TO {date_str}] AND created:[{date_str}T00:00:00 TO {date_str}T11:59:59]"),
            ("Slice-2 (12:00-23:59 UTC)", f"metadata.publication_date:[{date_str} TO {date_str}] AND created:[{date_str}T12:00:00 TO {date_str}T23:59:59]")
        ]
    else:
        slices = [("Full-Day", full_query)]

    for label, q in slices:
        if time.time() - start_time > MAX_RUNTIME_SECONDS:
            break
        saved_count, aff_saved_count = run_query_slice(
            session, headers, base_api, q, label, date_str,
            seen_hashes, new_hashes, seen_aff_hashes, new_aff_hashes,
            seen_record_ids, start_time, saved_count, aff_saved_count, start_pg=START_PAGE
        )

    return saved_count, aff_saved_count


def send_mail_with_csv(email_count, aff_count):
    gmail_user = os.getenv("GMAIL_USER", "").strip()
    gmail_pass = os.getenv("GMAIL_APP_PASSWORD", "").strip()
    recipient = os.getenv("RECIPIENT_EMAIL", "").strip() or gmail_user

    if not gmail_user or not gmail_pass:
        raise ValueError("Missing GMAIL_USER or GMAIL_APP_PASSWORD in GitHub Secrets!")

    msg = EmailMessage()
    msg["Subject"] = f"Zenodo Daily PDF Leads ({target_date}) - {email_count} Emails | {aff_count} Colleges"
    msg["From"] = gmail_user
    msg["To"] = recipient
    msg.set_content(
        f"Attached for {target_date}:\n"
        f"- {OUTPUT_CSV}: {email_count} MX-verified author emails (with Affiliation & Country)\n"
        f"- {AFFILIATIONS_CSV}: {aff_count} unique colleges/universities/institutes"
    )

    for path in (OUTPUT_CSV, AFFILIATIONS_CSV):
        if os.path.exists(path):
            with open(path, "rb") as f:
                msg.add_attachment(f.read(), maintype="text", subtype="csv", filename=os.path.basename(path))

    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as smtp:
        smtp.login(gmail_user, gmail_pass)
        smtp.send_message(msg)
    print(f"[SUCCESS] Mailed {OUTPUT_CSV} & {AFFILIATIONS_CSV} to {recipient}", flush=True)


if __name__ == "__main__":
    email_total, aff_total = 0, 0
    try:
        email_total, aff_total = harvest_zenodo_fast(target_date)
    finally:
        print(f"[FINAL] Emails: {email_total} | Unique Affiliations: {aff_total}", flush=True)
        send_mail_with_csv(email_total, aff_total)
