import os
import re
import io
import csv
import time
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
MAX_WORKERS = 5 if ZENODO_TOKEN else 3
MAX_API_RECORDS = 10000

print(f"[INFO] Starting Fast Zenodo Scraper + MX Verifier (size={PAGE_SIZE}, workers={MAX_WORKERS}) for date: {target_date}", flush=True)

HISTORY_FILE = "all_collected_emails_history.txt"
OUTPUT_CSV = f"zenodo_leads_{target_date}.csv"
MAX_RUNTIME_SECONDS = 78 * 60

BLOCKED_PREFIXES = (
    "publish@", "editor@", "publisher@", "journal@", "contact@",
    "submission@", "submissions@", "admin@", "info@", "support@",
    "noreply@", "no-reply@", "office@", "editorial@"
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

MX_CACHE = {}
mx_lock = threading.Lock()
file_lock = threading.Lock()

def build_headers():
    headers = {
        "User-Agent": "AcademicResearchHarvester/1.0 (mailto:research@example.org)",
        "Accept": "application/json"
    }
    if ZENODO_TOKEN:
        headers["Authorization"] = f"Bearer {ZENODO_TOKEN}"
        print("[INFO] Using ZENODO_TOKEN (authenticated fast mode).", flush=True)
    else:
        print("[WARN] No ZENODO_TOKEN found; running in guest mode.", flush=True)
    return headers

def load_history():
    if not os.path.exists(HISTORY_FILE):
        return set()
    with open(HISTORY_FILE, "r", encoding="utf-8") as f:
        return set(line.strip().lower() for line in f if line.strip())

def append_lead_threadsafe(row, email):
    with file_lock:
        with open(OUTPUT_CSV, "a", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(row)
            f.flush()
        with open(HISTORY_FILE, "a", encoding="utf-8") as f:
            f.write(email + "\n")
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
    if "@" not in email:
        return None
    user_part, domain = email.rsplit("@", 1)
    if domain in TYPO_FIXES:
        domain = TYPO_FIXES[domain]
        email = f"{user_part}@{domain}"
    if email.startswith(BLOCKED_PREFIXES):
        return None
    if domain in BLOCKED_DOMAINS or domain.endswith((".png", ".jpg", ".pdf")):
        return None
    if not (6 <= len(email) <= 80):
        return None
    if not has_valid_mx(domain):
        return None
    return email

def extract_pdf_emails(pdf_bytes):
    found = set()
    try:
        if b"%PDF" in pdf_bytes[:1024]:
            doc = fitz.open(stream=io.BytesIO(pdf_bytes), filetype="pdf")
            pages = {0, 1, len(doc) - 1} if len(doc) > 0 else set()
            for p in pages:
                if 0 <= p < len(doc):
                    text = doc[p].get_text("text")
                    for m in EMAIL_REGEX.findall(text):
                        verified = clean_and_verify_email(m)
                        if verified:
                            found.add(verified)
            doc.close()
    except Exception:
        pass
    return found

def gentle_get(session, url, params=None, timeout=40):
    for attempt in range(3):
        try:
            resp = session.get(url, params=params, timeout=timeout)
            if resp.status_code == 429:
                wait_sec = int(resp.headers.get("Retry-After", 60))
                print(f"[RATE-LIMIT 429] Sleeping {wait_sec}s...", flush=True)
                time.sleep(wait_sec)
                continue
            return resp
        except requests.RequestException:
            time.sleep(5)
    return None

def process_single_record(headers, item):
    rec_id = str(item.get("id", ""))
    title = item.get("metadata", {}).get("title", "No Title")[:100]
    files = item.get("files", [])
    pdf_link = next((f["links"]["self"] for f in files if f.get("key", "").lower().endswith(".pdf")), None)

    if not pdf_link and files:
        first_pdf = next((f.get("key") for f in files if f.get("key", "").lower().endswith(".pdf")), None)
        if first_pdf:
            pdf_link = f"https://zenodo.org/records/{rec_id}/files/{first_pdf}"

    if not pdf_link:
        return []

    with requests.Session() as s:
        s.headers.update(headers)
        pdf_resp = gentle_get(s, pdf_link, timeout=35)
        if pdf_resp is not None and pdf_resp.status_code == 200:
            emails = extract_pdf_emails(pdf_resp.content)
            return [(em, title, pdf_link) for em in emails]
    return []

def run_query_slice(session, headers, base_api, query, label, date_str, seen_emails, new_emails, seen_record_ids, start_time, saved_count):
    probe_params = {
        "q": query,
        "access_status": "open",
        "resource_type": "publication",
        "file_type": "pdf",
        "sort": "newest",
        "size": PAGE_SIZE,
        "page": 1
    }
    probe_resp = gentle_get(session, base_api, params=probe_params, timeout=45)
    if probe_resp is None or probe_resp.status_code != 200:
        print(f"[ERROR] Could not fetch total count for {label}.", flush=True)
        return saved_count

    total_hits = probe_resp.json().get("hits", {}).get("total", 0)
    usable_hits = min(total_hits, MAX_API_RECORDS)
    total_pages = max(1, (usable_hits + PAGE_SIZE - 1) // PAGE_SIZE)
    print(f"[INFO] {label}: {total_hits} papers ({total_pages} pages at size={PAGE_SIZE}).", flush=True)

    if total_hits == 0:
        return saved_count

    for pg in range(1, total_pages + 1):
        if time.time() - start_time > MAX_RUNTIME_SECONDS:
            print("[INFO] Reached 78-min safety cutoff. Wrapping up & emailing CSV...", flush=True)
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
        resp = probe_resp if pg == 1 else gentle_get(session, base_api, params=params, timeout=45)
        if resp is None or resp.status_code != 200:
            print(f"[WARN] Stopping {label} at Page {pg}", flush=True)
            break

        hits = resp.json().get("hits", {}).get("hits", [])
        print(f"[{label} | Page {pg}/{total_pages}] Processing {len(hits)} papers...", flush=True)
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
                for em, title, pdf_link in fut.result():
                    if em not in seen_emails and em not in new_emails:
                        new_emails.add(em)
                        saved_count += 1
                        append_lead_threadsafe([em, "Verified MX", date_str, title, pdf_link], em)
                        print(f"  [+] ({saved_count}) {em} [Verified MX]", flush=True)

        time.sleep(0.4)

    return saved_count

def harvest_zenodo_fast(date_str):
    start_time = time.time()
    seen_emails = load_history()
    print(f"[INFO] Loaded {len(seen_emails)} existing emails from history.", flush=True)

    with open(OUTPUT_CSV, "w", newline="", encoding="utf-8-sig") as f:
        writer = csv.writer(f)
        writer.writerow(["Author Email", "Verification Status", "Publication Date", "Title", "PDF URL"])
        f.flush()

    headers = build_headers()
    session = requests.Session()
    session.headers.update(headers)

    base_api = "https://zenodo.org/api/records"
    full_query = f"metadata.publication_date:[{date_str} TO {date_str}]"

    check_resp = gentle_get(session, base_api, params={
        "q": full_query, "access_status": "open", "resource_type": "publication",
        "file_type": "pdf", "size": 1, "page": 1
    }, timeout=45)

    total_daily = 0
    if check_resp is not None and check_resp.status_code == 200:
        total_daily = check_resp.json().get("hits", {}).get("total", 0)
    print(f"[INFO] Total daily papers for {date_str}: {total_daily}", flush=True)

    new_emails = set()
    seen_record_ids = set()
    saved_count = 0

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
        saved_count = run_query_slice(
            session, headers, base_api, q, label, date_str,
            seen_emails, new_emails, seen_record_ids, start_time, saved_count
        )

    return saved_count

def send_mail_with_csv(count):
    gmail_user = os.getenv("GMAIL_USER", "").strip()
    gmail_pass = os.getenv("GMAIL_APP_PASSWORD", "").strip()
    recipient = os.getenv("RECIPIENT_EMAIL", "").strip() or gmail_user

    if not gmail_user or not gmail_pass:
        raise ValueError("Missing GMAIL_USER or GMAIL_APP_PASSWORD in GitHub Secrets!")

    msg = EmailMessage()
    msg["Subject"] = f"Zenodo Daily Verified Leads ({target_date}) - {count} Emails"
    msg["From"] = gmail_user
    msg["To"] = recipient
    msg.set_content(f"Attached are {count} MX-verified author emails harvested for {target_date}.")

    if os.path.exists(OUTPUT_CSV):
        with open(OUTPUT_CSV, "rb") as f:
            msg.add_attachment(f.read(), maintype="text", subtype="csv", filename=OUTPUT_CSV)

    with smtplib.SMTP_SSL("smtp.gmail.com", 465) as smtp:
        smtp.login(gmail_user, gmail_pass)
        smtp.send_message(msg)
    print(f"[SUCCESS] Mailed {OUTPUT_CSV} ({count} verified leads) to {recipient}", flush=True)

if __name__ == "__main__":
    total = 0
    try:
        total = harvest_zenodo_fast(target_date)
    finally:
        print(f"[FINAL] Total MX-verified leads: {total}", flush=True)
        send_mail_with_csv(total)
