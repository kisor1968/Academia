"""
Departmental Assessment & Grading Portal  (single-file edition)

Run locally :  streamlit run question.py
Streamlit Community Cloud: set "Main file path" to question.py and add requirements.txt (+ packages.txt).

Roles: students (no login) / teachers (department-scoped, password) / admin.
First run prints a one-time `admin` password in the server log - sign in, change it, then
create teacher accounts from the Admin Console.

NOTE: data is saved in ./data . On Streamlit Community Cloud this folder is wiped on every
restart - use a server with a persistent disk (or an external database) for real use.
"""
import streamlit as st

st.set_page_config(page_title="Departmental Assessment Portal", page_icon="🎓", layout="centered")

import csv
import hashlib
import hmac
import inspect
import io
import json
import mimetypes
import os
import platform
import random
import re
import secrets
import tempfile
import threading
import time
import zipfile
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from functools import wraps
from pathlib import Path
from urllib.parse import quote
from html import escape as html_escape
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape

import pandas as pd
import requests
import streamlit.components.v1 as components

ss = st.session_state


# ======================================================================
# CONFIG — Central settings. Edit DEPARTMENTS / INSTITUTION_NAME / GRADE_SCALE to suit your college.
# ======================================================================
BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = Path(os.environ.get("PORTAL_DATA_DIR", BASE_DIR / "data"))
AUTH_DIR = DATA_DIR / "auth"

DEFAULT_LANGUAGE = "en"          # "en" or "bn" - language shown first

LOGO_FILES = ["pjc_logo.jpg", "pjc_logo.jpeg", "pjc_logo.png"]   # optional: put the college logo next to question.py
COPYRIGHT_YEAR = 2026
DEVELOPER_NAME = "Dr. Kisor Mukhopadhyay"
DEVELOPER_ROLE = "Associate Professor, Department of Physics"

INSTITUTION_NAME = "Prabhu Jagatbandhu College"
INSTITUTION_ADDRESS = "Jhorehat, Andul-Mouri, Howrah, West Bengal - 711302"

DEPARTMENTS = [
    "Bengali", "English", "Philosophy", "Political Science", "History", "Geography",
    "Sanskrit", "Economics", "Sociology", "Education", "Physics", "Chemistry",
    "Mathematics", "Electronics", "Computer Science", "Botany", "Zoology",
    "Food & Nutrition", "Commerce", "Library Science",
    "CVAC", "IDC", "AECC",
]

QUESTION_TYPES = {
    "mcq": "Multiple Choice (MCQ)",
    "short": "Short Answer",
    "long": "Long Answer / Descriptive",
    "code": "Programming / Code",
}
DEFAULT_MARKS = {"mcq": 1.0, "short": 2.0, "long": 5.0, "code": 10.0}

# Study materials / syllabus (stored per department, in one sub-folder per category)
MATERIAL_CATEGORIES = {
    "syllabus": "Syllabus",
    "notes": "Lecture Notes",
    "pyq": "Previous Year Questions",
    "assignment": "Assignments / Question Banks",
    "reference": "Reference Books & Other",
}
MATERIAL_EXTS = ["pdf", "doc", "docx", "ppt", "pptx", "xls", "xlsx", "txt", "png", "jpg", "jpeg", "zip"]
MAX_MATERIAL_MB = 25
# Tests, timing, student login, backups
TIMEZONE = "Asia/Kolkata"                         # all dates/times are shown and compared in this zone
LATE_GRACE_SECONDS = 120                          # a submission this long after the deadline is still "on time"
PIN_ITERATIONS = 100_000                          # PBKDF2 rounds for 6-digit student PINs (lockouts do the rest)
STUDENT_SESSION_HOURS = 3
BACKUP_EVERY_HOURS = 24                           # automatic backup if the newest one is older than this
KEEP_BACKUPS = 15

# Departmental library
LIBRARY_DEFAULTS = {
    "accession_prefix": "",                       # empty = first 3 letters of the department, e.g. PHY-00001
    "loan_days": {"student": 14, "teacher": 30, "staff": 30},
    "max_books": {"student": 3, "teacher": 10, "staff": 5},
    "fine_per_day": 1.0,                          # rupees per overdue day
    "grace_days": 0,
    "max_renewals": 2,
    "hold_days": 3,                               # how long a returned book is kept aside for the person who reserved it
    "cap_fine_at_price": True,                    # a fine never exceeds the price of the book
    "block_if_overdue": True,                     # no new issue while the member has an overdue book
    "block_if_unpaid_fine": True,                 # no new issue while the member has an unpaid fine
}
LIB_MEMBER_TYPES = {"student": "Student", "teacher": "Teacher", "staff": "Staff"}
LIB_RESOURCE_TYPES = ["Book", "Reference book", "Journal / Periodical", "Thesis / Project", "CD / DVD", "Other"]
LIB_SOURCES = ["Purchase", "Donation / Gift", "Exchange", "Grant / Project", "Other"]
LIB_LANGUAGES = ["English", "Bengali", "Hindi", "Sanskrit", "Other"]
LIB_CONDITIONS = ["Good", "Fair", "Poor"]
LIB_BOOK_STATUSES = ["In library", "Lost", "Withdrawn"]
LIB_REQUEST_STATUSES = ["New", "Approved", "Ordered", "Received", "Rejected"]

SEMESTERS = ["General"] + [str(i) for i in range(1, 9)]

DOC_EXTS = ["pdf", "png", "jpg", "jpeg"]      # descriptive answer scripts / output screenshots
CODE_EXTS = ["py", "txt"]                      # code files / editor output
MAX_UPLOAD_MB = 10

PASS_PERCENT = 40.0
GRADE_SCALE = [  # (minimum %, grade, description)
    (90, "O", "Outstanding"), (80, "A+", "Excellent"), (70, "A", "Very Good"),
    (60, "B+", "Good"), (50, "B", "Above Average"), (40, "C", "Pass"), (0, "F", "Fail"),
]

# Security
PBKDF2_ITERATIONS = 600_000
MAX_FAILED_LOGINS = 5
LOCKOUT_MINUTES = 5
SESSION_TIMEOUT_MIN = 30
MIN_PASSWORD_LEN = 10


# ======================================================================
# TRANSLATIONS_BN — Bengali wording for the portal. Edit freely - keys are the exact English texts used in the code.
# ======================================================================
BN = {
    "English": "ইংরেজি",
    "Bengali": "বাংলা",
    "Sanskrit": "সংস্কৃত",
    "Hindi": "হিন্দি",
    "Author(s)": "লেখক",
    "Edition": "সংস্করণ",
    "Volume": "খণ্ড",
    "Publisher": "প্রকাশক",
    "Place of publication": "প্রকাশনার স্থান",
    "Year": "সাল",
    "Pages": "পৃষ্ঠা",
    "ISBN": "ISBN",
    "Class No.": "শ্রেণি নম্বর",
    "Book No.": "বই নম্বর",
    "Subject": "বিষয়",
    "Keywords": "সূচক শব্দ",
    "Language": "ভাষা",
    "Availability": "প্রাপ্যতা",
    "{0} title(s) · {1} copies in the department library": "{0}টি বই (শিরোনাম) · বিভাগীয় গ্রন্থাগারে মোট {1}টি কপি",
    "Open a book to see its details": "বিস্তারিত দেখতে একটি বই বেছে নিন",
    "##### 📚 Copies": "##### 📚 কপিসমূহ",
    "##### 💻 Digital copy": "##### 💻 ডিজিটাল কপি",
    "Books with you": "আপনার কাছে থাকা বই",
    "Unpaid fines": "অনাদায়ী জরিমানা",
    "Loan period": "ধারের মেয়াদ",
    "{0} days": "{0} দিন",
    "##### 📗 Books you have now": "##### 📗 এখন আপনার কাছে যে বইগুলো আছে",
    "Cannot find a book? Suggest it — the librarian reviews every request.": "বই খুঁজে পাচ্ছেন না? প্রস্তাব করুন — গ্রন্থাগারিক প্রতিটি অনুরোধ দেখেন।",
    "📖 Departmental Library": "📖 বিভাগীয় গ্রন্থাগার",
    "Department of {0} — search the catalogue, read digital copies, reserve and request books": "{0} বিভাগ — ক্যাটালগ খুঁজুন, ডিজিটাল কপি পড়ুন, বই সংরক্ষণ ও অনুরোধ করুন",
    "The library catalogue of this department is empty. Please check back later.": "এই বিভাগের গ্রন্থাগার ক্যাটালগ এখনও ফাঁকা। পরে আবার দেখুন।",
    "No book matches your search.": "আপনার খোঁজের সঙ্গে কোনো বই মেলেনি।",
    "📖 Read online": "📖 অনলাইনে পড়ুন",
    "This digital copy can be read online only.": "এই ডিজিটাল কপি শুধু অনলাইনে পড়া যাবে।",
    "Sign in with your roll number and PIN (on the Take Assessment page) to see your library account.": "গ্রন্থাগারের অ্যাকাউন্ট দেখতে রোল নম্বর ও পিন দিয়ে লগইন করুন (মূল্যায়নে অংশ নিন পাতায়)।",
    "You are not a library member yet. Please ask the librarian to register you.": "আপনি এখনও গ্রন্থাগারের সদস্য নন। গ্রন্থাগারিককে বলুন আপনাকে নিবন্ধন করতে।",
    "Renew a book": "বই নবায়ন করুন",
    "🔄 Renew": "🔄 নবায়ন",
    "You have no books issued.": "আপনার নামে কোনো বই ইস্যু করা নেই।",
    "##### 📌 Your reservations": "##### 📌 আপনার সংরক্ষণসমূহ",
    "##### 🕘 Your borrowing history": "##### 🕘 আপনার ধার নেওয়ার ইতিহাস",
    "Title of the book": "বইয়ের নাম",
    "Why do you need it? (optional)": "কেন দরকার? (ঐচ্ছিক)",
    "📨 Send request": "📨 অনুরোধ পাঠান",
    "Copies": "কপি",
    "Available": "প্রাপ্য",
    "Accession No.": "অ্যাকসেশন নম্বর",
    "Copy": "কপি নং",
    "Location": "অবস্থান",
    "Due date": "ফেরতের নির্ধারিত তারিখ",
    "📌 Reserve this book": "📌 বইটি সংরক্ষণ করুন",
    "All copies are issued. Sign in with your roll number and PIN to reserve this book.": "সব কপি ইস্যু হয়ে গেছে। বইটি সংরক্ষণ করতে রোল নম্বর ও পিন দিয়ে লগইন করুন।",
    "Issued": "ইস্যুর তারিখ",
    "Days late": "দেরির দিন",
    "Fine so far": "এখন পর্যন্ত জরিমানা",
    "Cancel": "বাতিল করুন",
    "Your name and roll number": "আপনার নাম ও রোল নম্বর",
    "Please type the title of the book.": "বইয়ের নামটি লিখুন।",
    "🔍 Catalogue": "🔍 ক্যাটালগ",
    "👤 My Library Account": "👤 আমার গ্রন্থাগার অ্যাকাউন্ট",
    "📝 Request a Book": "📝 বইয়ের অনুরোধ",
    "All subjects": "সব বিষয়",
    "All languages": "সব ভাষা",
    "All books": "সব বই",
    "Available now": "এখন পাওয়া যাবে",
    "Preview not available for this digital copy.": "এই ডিজিটাল কপির প্রিভিউ দেখানো যাচ্ছে না।",
    "waiting": "অপেক্ষায়",
    "Returned": "ফেরত দেওয়ার তারিখ",
    "Fine": "জরিমানা",
    "Please wait a minute before sending another request.": "আরেকটি অনুরোধ পাঠানোর আগে এক মিনিট অপেক্ষা করুন।",
    "Thank you! Your request has been sent to the librarian.": "ধন্যবাদ! আপনার অনুরোধ গ্রন্থাগারিকের কাছে পাঠানো হয়েছে।",
    "Search title, author, subject, ISBN or accession no.": "নাম, লেখক, বিষয়, ISBN বা অ্যাকসেশন নম্বর খুঁজুন",
    "ready for you until {0}": "{0} পর্যন্ত আপনার জন্য রাখা আছে",
    "Members": "সদস্য",
    "👥 Add all students of the class list as members": "👥 ক্লাসের তালিকার সব শিক্ষার্থীকে সদস্য করুন",
    "#### ➕ Add a member": "#### ➕ সদস্য যোগ করুন",
    "Books issued now": "এখন ইস্যু করা বই",
    "Overdue books": "মেয়াদোত্তীর্ণ বই",
    "#### ⏰ Overdue books": "#### ⏰ মেয়াদোত্তীর্ণ বই",
    "#### 💰 Unpaid fines": "#### 💰 অনাদায়ী জরিমানা",
    "#### 📌 Reservations": "#### 📌 সংরক্ষণসমূহ",
    "#### 📝 Book requests from readers": "#### 📝 পাঠকদের বইয়ের অনুরোধ",
    "Titles": "শিরোনাম",
    "Copies (accessions)": "কপি (অ্যাকসেশন)",
    "Issued now": "এখন ইস্যু",
    "Lost": "হারানো",
    "Withdrawn": "বাতিল",
    "Total value of books": "বইয়ের মোট মূল্য",
    "Fines collected": "আদায় হওয়া জরিমানা",
    "**Books by subject**": "**বিষয় অনুযায়ী বই**",
    "#### 📥 Downloads": "#### 📥 ডাউনলোড",
    "📥 Accession register (CSV)": "📥 অ্যাকসেশন রেজিস্টার (CSV)",
    "🏛️ Library Desk": "🏛️ গ্রন্থাগার ডেস্ক",
    "Department of {0} — issue, return, members, fines and reports": "{0} বিভাগ — ইস্যু, ফেরত, সদস্য, জরিমানা ও প্রতিবেদন",
    "#### 📤 Issue a book": "#### 📤 বই ইস্যু করুন",
    "✅ Issue": "✅ ইস্যু করুন",
    "#### 📥 Return or renew a book": "#### 📥 বই ফেরত নিন বা নবায়ন করুন",
    "{0} new member(s) added.": "{0} জন নতুন সদস্য যোগ হয়েছে।",
    "Select member": "সদস্য বেছে নিন",
    "🗑️ Delete member": "🗑️ সদস্য মুছুন",
    "Member ID (roll number / staff ID)": "সদস্য আইডি (রোল নম্বর / কর্মী আইডি)",
    "Member type": "সদস্যের ধরন",
    "Semester / Designation (optional)": "সেমিস্টার / পদ (ঐচ্ছিক)",
    "Add member": "সদস্য যোগ করুন",
    "📥 Download overdue list (CSV)": "📥 মেয়াদোত্তীর্ণ তালিকা ডাউনলোড করুন (CSV)",
    "No overdue books 🎉": "কোনো মেয়াদোত্তীর্ণ বই নেই 🎉",
    "Select a fine": "একটি জরিমানা বেছে নিন",
    "💵 Mark as paid": "💵 পরিশোধিত চিহ্নিত করুন",
    "🤝 Waive the fine": "🤝 জরিমানা মকুব করুন",
    "No unpaid fines.": "কোনো অনাদায়ী জরিমানা নেই।",
    "Select a reservation": "একটি সংরক্ষণ বেছে নিন",
    "Cancel this reservation": "এই সংরক্ষণ বাতিল করুন",
    "No active reservations.": "কোনো সক্রিয় সংরক্ষণ নেই।",
    "Select a request": "একটি অনুরোধ বেছে নিন",
    "New status": "নতুন অবস্থা",
    "Remark (optional)": "মন্তব্য (ঐচ্ছিক)",
    "💾 Update request": "💾 অনুরোধ হালনাগাদ করুন",
    "No requests yet.": "এখনও কোনো অনুরোধ নেই।",
    "The accession register is empty.": "অ্যাকসেশন রেজিস্টার ফাঁকা।",
    "**Most borrowed books**": "**সবচেয়ে বেশি ধার নেওয়া বই**",
    "**Books issued per month**": "**মাসওয়ারি ইস্যু করা বই**",
    "📥 Circulation history (CSV)": "📥 লেনদেনের ইতিহাস (CSV)",
    "This book is not currently issued.": "এই বইটি এখন ইস্যু করা নেই।",
    "**{0}**\n\nIssued to **{1}** ({2}) on {3} · due **{4}** · renewals: {5}": "**{0}**\n\n**{1}** ({2})-কে {3} তারিখে ইস্যু · ফেরতের তারিখ **{4}** · নবায়ন: {5} বার",
    "↩️ Return": "↩️ ফেরত নিন",
    "✅ Unblock": "✅ আনব্লক করুন",
    "⛔ Block": "⛔ ব্লক করুন",
    "Enter a member ID and a name.": "সদস্য আইডি ও নাম লিখুন।",
    "Member ID": "সদস্য আইডি",
    "🔁 Issue / Return": "🔁 ইস্যু / ফেরত",
    "👥 Members": "👥 সদস্য",
    "⏰ Overdue & Fines": "⏰ মেয়াদোত্তীর্ণ ও জরিমানা",
    "📌 Reservations & Requests": "📌 সংরক্ষণ ও অনুরোধ",
    "📊 Reports": "📊 প্রতিবেদন",
    "Accession No. (scan or type)": "অ্যাকসেশন নম্বর (স্ক্যান করুন বা লিখুন)",
    "👤 {0} · {1} · books out: {2}/{3} · unpaid fines: ₹{4:.2f}": "👤 {0} · {1} · বই নিয়েছেন: {2}/{3} · অনাদায়ী জরিমানা: ₹{4:.2f}",
    "Member not found.": "সদস্যকে পাওয়া যায়নি।",
    "Overdue by {0} day(s). Fine: ₹{1:.2f}": "{0} দিন দেরি। জরিমানা: ₹{1:.2f}",
    "Fine collected now": "জরিমানা এখনই আদায় হয়েছে",
    "⚠️ Mark this book as lost": "⚠️ বইটি হারিয়ে গেছে বলে চিহ্নিত করুন",
    "I confirm the book is lost": "আমি নিশ্চিত করছি বইটি হারিয়ে গেছে",
    "Mark as lost": "হারানো হিসেবে চিহ্নিত করুন",
    "📌 Reserved for {0} — keep this book aside.": "📌 {0}-এর জন্য সংরক্ষিত — বইটি আলাদা করে রাখুন।",
    "Books out": "নেওয়া বই",
    "A member with this ID already exists.": "এই আইডির একজন সদস্য আগেই আছেন।",
    "Loan": "লেনদেন",
    "Placed": "সংরক্ষণের তারিখ",
    "Keep until": "রাখা হবে পর্যন্ত",
    "Request": "অনুরোধ নং",
    "Requested by": "অনুরোধকারী",
    "Remark": "মন্তব্য",
    "This member still has books issued.": "এই সদস্যের নামে এখনও বই ইস্যু করা আছে।",
    "Active": "সক্রিয়",
    "Blocked": "ব্লক করা",
    "Ready (kept aside)": "প্রস্তুত (আলাদা করে রাখা)",
    "Waiting": "অপেক্ষায়",
    "Title *": "নাম *",
    "Subtitle": "উপনাম",
    "Author(s) *": "লেখক *",
    "Source": "উৎস",
    "Vendor / Donor": "সরবরাহকারী / দাতা",
    "Price (₹)": "মূল্য (₹)",
    "Bill No.": "বিল নম্বর",
    "Bill date (YYYY-MM-DD)": "বিলের তারিখ (YYYY-MM-DD)",
    "Shelf / Location": "তাক / অবস্থান",
    "Condition": "অবস্থা",
    "Remarks": "মন্তব্য",
    "Next accession number: **{0}**. Leave the accession box empty to use it.": "পরবর্তী অ্যাকসেশন নম্বর: **{0}**। এটি ব্যবহার করতে অ্যাকসেশন ঘরটি ফাঁকা রাখুন।",
    "Saved: {0}": "সংরক্ষিত: {0}",
    "Import an existing accession register. The first row must contain the column names (download the template).": "বিদ্যমান অ্যাকসেশন রেজিস্টার আমদানি করুন। প্রথম সারিতে কলামের নাম থাকতে হবে (টেমপ্লেট ডাউনলোড করুন)।",
    "Upload the register (CSV)": "রেজিস্টার আপলোড করুন (CSV)",
    "Accessions shown": "দেখানো অ্যাকসেশন",
    "Select an accession to edit": "সম্পাদনার জন্য একটি অ্যাকসেশন বেছে নিন",
    "#### ✏️ Edit {0}": "#### ✏️ {0} সম্পাদনা",
    "Add more copies of this title": "এই বইয়ের আরও কপি যোগ করুন",
    "➕ Add copies": "➕ কপি যোগ করুন",
    "🗑️ Delete this accession": "🗑️ এই অ্যাকসেশন মুছুন",
    "Print barcode labels (24 per A4 page) to stick on the books. A barcode scanner types the accession number into the Library Desk.": "বইয়ে লাগানোর জন্য বারকোড লেবেল ছাপুন (প্রতি A4 পাতায় ২৪টি)। বারকোড স্ক্যানার অ্যাকসেশন নম্বর গ্রন্থাগার ডেস্কে নিজেই লিখে দেয়।",
    "From accession": "এই অ্যাকসেশন থেকে",
    "To accession": "এই অ্যাকসেশন পর্যন্ত",
    "{0} label(s) will be printed.": "{0}টি লেবেল ছাপা হবে।",
    "🏷️ Create the label sheet": "🏷️ লেবেলের পাতা তৈরি করুন",
    "🗂️ Library Stock": "🗂️ গ্রন্থাগার ভান্ডার",
    "Department of {0} — accession register, new books, labels and lending rules": "{0} বিভাগ — অ্যাকসেশন রেজিস্টার, নতুন বই, লেবেল ও ধার দেওয়ার নিয়ম",
    "Classification number, e.g. DDC 530": "শ্রেণিবিন্যাস নম্বর, যেমন DDC 530",
    "Accession No. (optional)": "অ্যাকসেশন নম্বর (ঐচ্ছিক)",
    "Date of accession": "অ্যাকসেশনের তারিখ",
    "Number of copies": "কপির সংখ্যা",
    "Digital copy (PDF) — optional": "ডিজিটাল কপি (PDF) — ঐচ্ছিক",
    "Readers may download it": "পাঠকরা ডাউনলোড করতে পারবেন",
    "💾 Save to the accession register": "💾 অ্যাকসেশন রেজিস্টারে সংরক্ষণ করুন",
    "📥 Import books": "📥 বই আমদানি করুন",
    "Imported {0} accession(s).": "{0}টি অ্যাকসেশন আমদানি হয়েছে।",
    "Book status": "বইয়ের অবস্থা",
    "Can be issued to readers": "পাঠকদের ইস্যু করা যাবে",
    "Digital copy (PDF) — add or replace": "ডিজিটাল কপি (PDF) — যোগ বা বদলান",
    "Added: {0}": "যোগ হয়েছে: {0}",
    "⬇️ Download labels (PDF)": "⬇️ লেবেল ডাউনলোড করুন (PDF)",
    "##### 📏 Lending rules": "##### 📏 ধার দেওয়ার নিয়ম",
    "Fine per day (₹)": "প্রতিদিনের জরিমানা (₹)",
    "Grace days": "অতিরিক্ত ছাড়ের দিন",
    "Max renewals": "সর্বোচ্চ নবায়ন",
    "Reservation kept (days)": "সংরক্ষণ রাখা হবে (দিন)",
    "A fine never exceeds the price of the book": "জরিমানা কখনো বইয়ের মূল্যের বেশি হবে না",
    "Do not issue to a member who has an overdue book": "মেয়াদোত্তীর্ণ বই থাকলে নতুন বই ইস্যু করবেন না",
    "Do not issue to a member who has an unpaid fine": "অনাদায়ী জরিমানা থাকলে নতুন বই ইস্যু করবেন না",
    "Accession number prefix": "অ্যাকসেশন নম্বরের উপসর্গ",
    "💾 Save the rules": "💾 নিয়মগুলো সংরক্ষণ করুন",
    "Saved.": "সংরক্ষিত হয়েছে।",
    "Title and author are required.": "নাম ও লেখক আবশ্যক।",
    "The digital copy is larger than {0} MB.": "ডিজিটাল কপিটি {0} MB-এর চেয়ে বড়।",
    "No rows found. Check the first (header) row.": "কোনো সারি পাওয়া যায়নি। প্রথম (শিরোনাম) সারিটি দেখে নিন।",
    "Importing…": "আমদানি হচ্ছে…",
    "Price": "মূল্য",
    "Loan days — {0}": "ধারের দিন — {0}",
    "Max books — {0}": "সর্বোচ্চ বই — {0}",
    "Empty = first three letters of the department, e.g. PHY": "ফাঁকা = বিভাগের প্রথম তিন অক্ষর, যেমন PHY",
    "➕ Add a book": "➕ বই যোগ করুন",
    "📥 Bulk import": "📥 একসঙ্গে আমদানি",
    "🗂️ Accession register": "🗂️ অ্যাকসেশন রেজিস্টার",
    "🏷️ Labels": "🏷️ লেবেল",
    "⚙️ Lending rules": "⚙️ ধার দেওয়ার নিয়ম",
    "Accession number {0} already exists.": "অ্যাকসেশন নম্বর {0} আগেই আছে।",
    "This book has lending history, so it cannot be deleted. Set its status to Withdrawn instead.": "এই বইয়ের ধারের ইতিহাস আছে, তাই মুছে ফেলা যাবে না। এর অবস্থা ‘বাতিল’ করুন।",
    "{0} row(s) skipped:": "{0}টি সারি বাদ গেছে:",
    "Search the register": "রেজিস্টারে খুঁজুন",
    "Accession number {0} was not found.": "অ্যাকসেশন নম্বর {0} পাওয়া যায়নি।",
    "This book is marked as {0}, so it cannot be issued.": "বইটি ‘{0}’ হিসেবে চিহ্নিত, তাই ইস্যু করা যাবে না।",
    "This is a reference book — it can be read in the library only.": "এটি একটি রেফারেন্স বই — শুধু গ্রন্থাগারে পড়া যাবে।",
    "This book is already issued to {0}.": "বইটি আগেই {0}-কে ইস্যু করা হয়েছে।",
    "Member {0} was not found. Add the member first.": "সদস্য {0} পাওয়া যায়নি। আগে সদস্য যোগ করুন।",
    "This member is blocked.": "এই সদস্য ব্লক করা আছেন।",
    "{0} has reached the limit of {1} book(s).": "{0} সর্বোচ্চ {1}টি বইয়ের সীমায় পৌঁছেছেন।",
    "{0} has an overdue book. Return it first.": "{0}-এর একটি বই মেয়াদোত্তীর্ণ। আগে সেটি ফেরত দিন।",
    "{0} has an unpaid fine of ₹{1:.2f}. Collect or waive it first.": "{0}-এর ₹{1:.2f} জরিমানা অনাদায়ী। আগে আদায় বা মকুব করুন।",
    "This title is kept aside for {0} (reserved).": "এই বইটি {0}-এর জন্য আলাদা করে রাখা আছে (সংরক্ষিত)।",
    "Issued to {0}. Due on {1}.": "{0}-কে ইস্যু করা হয়েছে। ফেরতের তারিখ {1}।",
    "Returned from {0}.": "{0}-এর কাছ থেকে ফেরত নেওয়া হয়েছে।",
    "No more renewals allowed ({0}).": "আর নবায়ন করা যাবে না ({0})।",
    "An overdue book cannot be renewed. Return it and pay the fine.": "মেয়াদোত্তীর্ণ বই নবায়ন করা যায় না। ফেরত দিন এবং জরিমানা দিন।",
    "This title is reserved by another reader, so it cannot be renewed.": "বইটি অন্য একজন পাঠক সংরক্ষণ করেছেন, তাই নবায়ন করা যাবে না।",
    "Renewed. New due date: {0}.": "নবায়ন হয়েছে। নতুন ফেরতের তারিখ: {0}।",
    "Marked as lost. Charge: ₹{0:.2f}.": "হারানো হিসেবে চিহ্নিত। ক্ষতিপূরণ: ₹{0:.2f}।",
    "You already have this title issued or reserved.": "এই বইটি আপনার নামে আগেই ইস্যু বা সংরক্ষিত আছে।",
    "A copy is available now — ask the librarian to issue it.": "এখন একটি কপি পাওয়া যাচ্ছে — গ্রন্থাগারিককে ইস্যু করতে বলুন।",
    "Reserved. The librarian will keep a copy aside when it is returned.": "সংরক্ষিত হয়েছে। ফেরত এলে গ্রন্থাগারিক একটি কপি আলাদা করে রাখবেন।",
    "Staff": "কর্মী",
    "Book": "বই",
    "Reference book": "রেফারেন্স বই",
    "Journal / Periodical": "জার্নাল / সাময়িকী",
    "Thesis / Project": "থিসিস / প্রকল্প",
    "CD / DVD": "সিডি / ডিভিডি",
    "Other": "অন্যান্য",
    "Purchase": "ক্রয়",
    "Donation / Gift": "দান / উপহার",
    "Exchange": "বিনিময়",
    "Grant / Project": "অনুদান / প্রকল্প",
    "Hindi": "হিন্দি",
    "Good": "ভালো",
    "Fair": "মোটামুটি",
    "Poor": "খারাপ",
    "In library": "গ্রন্থাগারে আছে",
    "New": "নতুন",
    "Approved": "অনুমোদিত",
    "Ordered": "অর্ডার করা হয়েছে",
    "Received": "পাওয়া গেছে",
    "Rejected": "বাতিল",
    "Reference only": "শুধু রেফারেন্স",
    "Question picture (optional) — for formulas, graphs or diagrams": "প্রশ্নের ছবি (ঐচ্ছিক) — সূত্র, গ্রাফ বা চিত্রের জন্য",
    "Add or replace the question picture (optional)": "প্রশ্নের ছবি যোগ বা বদলান (ঐচ্ছিক)",
    "Remove the current picture": "বর্তমান ছবিটি সরান",
    "That picture could not be read. Please upload a PNG or JPG.": "ছবিটি পড়া যায়নি। অনুগ্রহ করে PNG বা JPG আপলোড করুন।",
    "🧮 Math & formula helper — type formulas and see them instantly (free)": "🧮 গণিত ও সূত্র সহায়ক — সূত্র লিখুন, সঙ্গে সঙ্গে দেখুন (বিনামূল্যে)",
    "Write a formula between dollar signs, for example $\\frac{a}{b}$. Students then see a proper fraction. Choose a template below, change it, and press Add.": "ডলার চিহ্নের মাঝে সূত্র লিখুন, যেমন $\\frac{a}{b}$। তাহলে শিক্ষার্থীরা সঠিক ভগ্নাংশ দেখবে। নিচ থেকে একটি টেমপ্লেট বেছে বদলান, তারপর যোগ করুন চাপুন।",
    "Template": "টেমপ্লেট",
    "Formula (LaTeX)": "সূত্র (LaTeX)",
    "**Preview:**": "**প্রিভিউ:**",
    "Found {0} question(s) in {1}. Untick any you do not want and check the numbers.": "{1}-এ {0}টি প্রশ্ন পাওয়া গেছে। যেগুলো চান না তার টিক তুলে দিন এবং নম্বরগুলো দেখে নিন।",
    "💾 Save the selected questions": "💾 নির্বাচিত প্রশ্নগুলো সংরক্ষণ করুন",
    "Papers with formulas, fractions or diagrams cannot be turned into clean text by any free tool. Choose **As pictures**: each question is cut out of the paper exactly as it looks, so no formula can break. (You can still type a text version of any question afterwards.)": "সূত্র, ভগ্নাংশ বা চিত্রযুক্ত প্রশ্নপত্র কোনো বিনামূল্যের টুল দিয়েই পরিষ্কার লেখায় রূপান্তর করা যায় না। **ছবি হিসেবে** বেছে নিন: প্রতিটি প্রশ্ন প্রশ্নপত্র থেকে হুবহু যেমন দেখায় তেমনই কেটে নেওয়া হয়, তাই কোনো সূত্র ভাঙে না। (পরে যেকোনো প্রশ্নের লেখা সংস্করণও টাইপ করতে পারবেন।)",
    "How should the questions be imported?": "প্রশ্নগুলো কীভাবে আমদানি হবে?",
    "🔎 Find the questions": "🔎 প্রশ্নগুলো খুঁজুন",
    "No questions could be found in this file.": "এই ফাইলে কোনো প্রশ্ন পাওয়া যায়নি।",
    "Question numbers were not detected, so each page became one question.": "প্রশ্নের নম্বর শনাক্ত করা যায়নি, তাই প্রতিটি পাতা একটি করে প্রশ্ন হয়েছে।",
    "Include": "অন্তর্ভুক্ত করুন",
    "Cutting the questions out of the paper…": "প্রশ্নপত্র থেকে প্রশ্নগুলো কেটে নেওয়া হচ্ছে…",
    "⚠️ This PDF seems to contain formulas or special symbols. As text they will break — please choose **As pictures** above.": "⚠️ এই PDF-এ সূত্র বা বিশেষ চিহ্ন আছে বলে মনে হচ্ছে। লেখা হিসেবে আমদানি করলে সেগুলো ভেঙে যাবে — ওপরে **ছবি হিসেবে** বেছে নিন।",
    "🖼️ As pictures (best for formulas and diagrams)": "🖼️ ছবি হিসেবে (সূত্র ও চিত্রের জন্য সেরা)",
    "📝 As text (plain questions only)": "📝 লেখা হিসেবে (শুধু সাধারণ প্রশ্নের জন্য)",
    "Fraction": "ভগ্নাংশ",
    "Power (superscript)": "ঘাত (উপরের সংখ্যা)",
    "Subscript": "নিম্নলিপি (নিচের সংখ্যা)",
    "Square root": "বর্গমূল",
    "nth root": "n-তম মূল",
    "Integral": "সমাকলন",
    "Sum": "যোগফল (সিগমা)",
    "Limit": "সীমা",
    "Derivative": "অন্তরকলন",
    "Partial derivative": "আংশিক অন্তরকলন",
    "Vector": "ভেক্টর",
    "Dot and cross product": "ডট ও ক্রস গুণফল",
    "Greek letters": "গ্রিক অক্ষর",
    "Signs": "চিহ্ন",
    "Degree and units": "ডিগ্রি ও এককসমূহ",
    "Matrix": "ম্যাট্রিক্স",
    "Chemical formula": "রাসায়নিক সংকেত",
    "See the question picture below.": "প্রশ্নটি নিচের ছবিতে দেখুন।",
    "Some formulas may have been read incorrectly. Check each question, or re-import this paper As pictures.": "কিছু সূত্র ভুলভাবে পড়া হয়ে থাকতে পারে। প্রতিটি প্রশ্ন দেখে নিন, অথবা এই প্রশ্নপত্র ছবি হিসেবে আবার আমদানি করুন।",
    "CVAC": "CVAC",
    "IDC": "IDC",
    "AECC": "AECC",
    "🔍 Preview Material": "🔍 সামগ্রী প্রিভিউ দেখুন",
    "Page": "পাতা",
    "of {0} page(s)": "মোট {0}টি পাতার মধ্যে",
    "🔗 Open the full PDF in a new tab": "🔗 পুরো PDF নতুন ট্যাবে খুলুন",
    "Preview not available for this PDF (it may be password-protected or damaged). Please download it.": "এই PDF-এর প্রিভিউ দেখানো যাচ্ছে না (পাসওয়ার্ড দেওয়া বা নষ্ট হতে পারে)। অনুগ্রহ করে ডাউনলোড করুন।",
    "Preview not available for this image.": "এই ছবির প্রিভিউ দেখানো যাচ্ছে না।",
    "Showing the text only (pictures and formatting are not shown).": "শুধু লেখা দেখানো হচ্ছে (ছবি ও বিন্যাস দেখানো হয় না)।",
    "Direct preview is not available for this file type.": "এই ধরনের ফাইলের সরাসরি প্রিভিউ পাওয়া যায় না।",
    "Slide": "স্লাইড",
    "##### 📸 Save pages as pictures (screenshots)": "##### 📸 পাতাগুলো ছবি (স্ক্রিনশট) হিসেবে সংরক্ষণ করুন",
    "Pages to capture (examples: 3 · 2-5 · 1,4,7)": "যে পাতাগুলো নিতে চান (যেমন: 3 · 2-5 · 1,4,7)",
    "Picture quality": "ছবির মান",
    "Standard": "সাধারণ",
    "High (sharper, larger file)": "উচ্চ (আরও স্পষ্ট, ফাইল বড়)",
    "📸 Create screenshot": "📸 স্ক্রিনশট তৈরি করুন",
    "Please enter valid page numbers between 1 and {0}.": "1 থেকে {0}-এর মধ্যে সঠিক পাতার নম্বর লিখুন।",
    "You can capture at most {0} pages at a time.": "একসঙ্গে সর্বোচ্চ {0}টি পাতা নেওয়া যায়।",
    "Creating the picture(s)…": "ছবি তৈরি হচ্ছে…",
    "Ready: {0} page(s) captured.": "প্রস্তুত: {0}টি পাতা নেওয়া হয়েছে।",
    "⬇️ Download picture (PNG)": "⬇️ ছবি ডাউনলোড করুন (PNG)",
    "⬇️ Download pictures (ZIP)": "⬇️ ছবিগুলো ডাউনলোড করুন (ZIP)",
    "Screenshot could not be created for this file.": "এই ফাইলের স্ক্রিনশট তৈরি করা যায়নি।",
    "🔤 Bengali writing helper — type in English letters, get Bengali": "🔤 বাংলা লেখার সহায়ক — ইংরেজি অক্ষরে লিখুন, বাংলা পান",
    "Added. Check the field in the form below.": "যোগ হয়েছে। নিচের ফর্মের ঘরটি দেখে নিন।",
    "⌨️ Phonetic typing": "⌨️ ধ্বনিভিত্তিক টাইপিং",
    "🌐 Translate English → Bengali": "🌐 ইংরেজি → বাংলা অনুবাদ",
    "Type the Bengali words in English letters. Put English words or formulas in {curly braces} to keep them unchanged.": "বাংলা শব্দগুলো ইংরেজি অক্ষরে লিখুন। ইংরেজি শব্দ বা সূত্র যেমন আছে তেমন রাখতে {curly braces}-এর ভিতরে লিখুন।",
    "Type here (English letters)": "এখানে লিখুন (ইংরেজি অক্ষরে)",
    "Write numbers in Bengali digits (০১২৩…)": "সংখ্যা বাংলা অঙ্কে লিখুন (০১২৩…)",
    "Turn a full stop into । ": "ফুলস্টপকে ‘।’ করুন ",
    "**Bengali result** (press the copy icon, or use the button below):": "**বাংলা ফল** (কপি আইকনে চাপুন, অথবা নিচের বোতাম ব্যবহার করুন):",
    "📋 Typing guide": "📋 টাইপিং নির্দেশিকা",
    "Machine translation by Google Translate. The English text is sent over the internet. Always read and correct the result before using it.": "Google Translate-এর যান্ত্রিক অনুবাদ। ইংরেজি লেখাটি ইন্টারনেটে পাঠানো হয়। ব্যবহারের আগে ফলাফল পড়ে ঠিক করে নিন।",
    "English text": "ইংরেজি লেখা",
    "🌐 Translate": "🌐 অনুবাদ করুন",
    "Please type some English text first.": "আগে কিছু ইংরেজি লেখা লিখুন।",
    "The translation service could not be reached. Please use phonetic typing instead.": "অনুবাদ পরিষেবায় পৌঁছানো যায়নি। অনুগ্রহ করে ধ্বনিভিত্তিক টাইপিং ব্যবহার করুন।",
    "Put the Bengali text into": "বাংলা লেখাটি যে ঘরে বসাবেন",
    "➕ Add to this field": "➕ এই ঘরে যোগ করুন",
    "Question prompt": "প্রশ্ন",
    "💡 To write in Bengali, use the 🔤 Bengali writing helper above, copy the result and paste it here.": "💡 বাংলায় লিখতে ওপরের 🔤 বাংলা লেখার সহায়ক ব্যবহার করুন, ফলাফল কপি করে এখানে পেস্ট করুন।",
    "Choose your language — English or বাংলা — at the top of this panel.": "এই প্যানেলের উপরে ভাষা বেছে নিন — English বা বাংলা।",
    "On **Home**, select your department and press **Enter Student Portal**.": "**হোম** পাতায় আপনার বিভাগ বেছে নিয়ে **শিক্ষার্থী পোর্টালে প্রবেশ করুন** চাপুন।",
    "Sign in with the roll number and PIN given by your teacher. If no class list exists yet, just type your name and roll number.": "শিক্ষকের দেওয়া রোল নম্বর ও পিন দিয়ে লগইন করুন। ক্লাসের তালিকা না থাকলে শুধু নিজের নাম ও রোল নম্বর লিখুন।",
    "Open **Take Assessment**, choose a test and press **Start test**. For timed tests the clock starts at once — do not refresh the page.": "**মূল্যায়নে অংশ নিন** খুলে একটি পরীক্ষা বেছে **পরীক্ষা শুরু করুন** চাপুন। সময়সীমার পরীক্ষায় ঘড়ি সঙ্গে সঙ্গে চালু হয় — পাতা রিফ্রেশ করবেন না।",
    "Answer every question. Upload your handwritten pages or code file where asked, then press **Review My Answers**.": "সব প্রশ্নের উত্তর দিন। যেখানে বলা আছে সেখানে হাতে লেখা পাতা বা কোড ফাইল আপলোড করুন, তারপর **আমার উত্তর দেখুন** চাপুন।",
    "Check your answers, edit anything you want, tick the confirmation box and press **Final Submit**. Save your Submission ID and PIN if they are shown.": "উত্তর দেখে নিন, প্রয়োজনে বদলান, নিশ্চিতকরণের ঘরে টিক দিয়ে **চূড়ান্ত জমা দিন** চাপুন। জমার আইডি ও পিন দেখানো হলে সেটি লিখে রাখুন।",
    "When your teacher finishes marking, open **My Report Card** to see your marks and download your report card.": "শিক্ষক নম্বর দেওয়া শেষ করলে **আমার রিপোর্ট কার্ড** খুলে নম্বর দেখুন ও রিপোর্ট কার্ড ডাউনলোড করুন।",
    "Open **Study Materials** any time to download your department's syllabus, notes and question papers.": "**অধ্যয়ন সামগ্রী** পাতা থেকে যেকোনো সময় আপনার বিভাগের সিলেবাস, নোট ও প্রশ্নপত্র ডাউনলোড করুন।",
    "Select your department on **Home**, open **Faculty Login** and sign in with the username and temporary password from the administrator. Choose a new password when asked.": "**হোম** পাতায় আপনার বিভাগ বেছে **শিক্ষক লগইন** খুলুন এবং অ্যাডমিনিস্ট্রেটরের দেওয়া ইউজারনেম ও অস্থায়ী পাসওয়ার্ড দিয়ে লগইন করুন। বলা হলে নতুন পাসওয়ার্ড দিন।",
    "**Question Creator:** add questions with a number, marks, type and answer key — or import them from a PDF.": "**প্রশ্ন তৈরি:** নম্বর, পূর্ণমান, ধরন ও সঠিক উত্তর দিয়ে প্রশ্ন যোগ করুন — অথবা PDF থেকে আমদানি করুন।",
    "**Students:** import your class list (CSV) and download the PIN sheet — PINs are shown only once.": "**শিক্ষার্থী:** ক্লাসের তালিকা (CSV) আমদানি করুন এবং পিন তালিকা ডাউনলোড করুন — পিন শুধু একবারই দেখানো হয়।",
    "**Upload Materials:** put the syllabus, notes and question papers in your department's folders.": "**সামগ্রী আপলোড:** আপনার বিভাগের ফোল্ডারে সিলেবাস, নোট ও প্রশ্নপত্র রাখুন।",
    "**Evaluation:** open each submission, give marks and remarks to written and code answers, then press **Finalise** to create the report card.": "**মূল্যায়ন:** প্রতিটি জমা খুলে লিখিত ও কোড উত্তরে নম্বর ও মন্তব্য দিন, তারপর রিপোর্ট কার্ড তৈরি করতে **চূড়ান্ত করুন** চাপুন।",
    "**Analytics:** see averages, score distribution, weak questions and test comparison, and download the results as CSV.": "**বিশ্লেষণ:** গড়, নম্বর বণ্টন, দুর্বল প্রশ্ন ও পরীক্ষার তুলনা দেখুন এবং ফলাফল CSV হিসেবে ডাউনলোড করুন।",
    "Sign out from **Account** when you finish, especially on a shared computer.": "কাজ শেষে, বিশেষ করে সবার ব্যবহারের কম্পিউটারে, **অ্যাকাউন্ট** থেকে লগ আউট করুন।",
    "Open **Faculty Login** and sign in as `admin`; set a new permanent password.": "**শিক্ষক লগইন** খুলে `admin` হিসেবে লগইন করুন এবং একটি নতুন স্থায়ী পাসওয়ার্ড দিন।",
    "In **Admin Console → Faculty Accounts**, choose a department first, then create each teacher's username and temporary password.": "**অ্যাডমিন কনসোল → শিক্ষক অ্যাকাউন্ট**-এ আগে বিভাগ বেছে নিন, তারপর প্রতিটি শিক্ষকের ইউজারনেম ও অস্থায়ী পাসওয়ার্ড তৈরি করুন।",
    "Use **Reset password** if a teacher forgets theirs, and **Delete account** when someone leaves.": "কোনো শিক্ষক পাসওয়ার্ড ভুলে গেলে **পাসওয়ার্ড রিসেট করুন**, কেউ চলে গেলে **অ্যাকাউন্ট মুছুন** ব্যবহার করুন।",
    "In **Storage & Backup**, press **Test connection** after any setup change and **Back up now** before big changes. Restore only when really needed.": "**সংরক্ষণ ও ব্যাকআপ**-এ সেটআপ বদলালে **সংযোগ পরীক্ষা** এবং বড় পরিবর্তনের আগে **এখনই ব্যাকআপ নিন** চাপুন। সত্যিই দরকার হলে তবেই পুনরুদ্ধার করুন।",
    "Check the **Audit Log** now and then for failed sign-ins and other security events.": "ব্যর্থ লগইন ও অন্যান্য নিরাপত্তা ঘটনার জন্য মাঝে মাঝে **অডিট লগ** দেখুন।",
    "Remove inappropriate entries from **Reviews**.": "**রিভিউ** পাতা থেকে অনুপযুক্ত মন্তব্য মুছে দিন।",
    "🎓 Students": "🎓 শিক্ষার্থী",
    "👨‍🏫 Teachers": "👨‍🏫 শিক্ষক",
    "🛡️ Administrators": "🛡️ অ্যাডমিনিস্ট্রেটর",
    "I forgot my PIN. What should I do?": "আমি পিন ভুলে গেছি। কী করব?",
    "Ask your teacher to open **Students**, select your name and press **Generate new PIN**. Your old PIN stops working.": "শিক্ষককে **শিক্ষার্থী** পাতায় আপনার নাম বেছে **নতুন পিন তৈরি করুন** চাপতে বলুন। পুরনো পিন আর কাজ করবে না।",
    "What happens if I refresh the page during a test?": "পরীক্ষার সময় পাতা রিফ্রেশ করলে কী হয়?",
    "Answers you have not submitted are lost, but the test clock keeps running. Sign in again and press **Resume test**. Avoid refreshing and keep your internet on.": "জমা না দেওয়া উত্তর হারিয়ে যায়, কিন্তু পরীক্ষার ঘড়ি চলতে থাকে। আবার লগইন করে **পরীক্ষা চালিয়ে যান** চাপুন। রিফ্রেশ করবেন না এবং ইন্টারনেট চালু রাখুন।",
    "What if the time ends while I am writing?": "লেখার সময় সময় শেষ হয়ে গেলে কী হবে?",
    "Your answers are submitted automatically and marked as auto-submitted. If the page could not react immediately, the submission is also marked late and your teacher decides what to do.": "আপনার উত্তর নিজে থেকেই জমা হয়ে যায় এবং স্বয়ংক্রিয় জমা হিসেবে চিহ্নিত হয়। পাতা সঙ্গে সঙ্গে সাড়া না দিতে পারলে জমাটি দেরিতে জমা হিসেবেও চিহ্নিত হয় এবং শিক্ষক সিদ্ধান্ত নেন।",
    "Can I take a test twice?": "আমি কি একই পরীক্ষা দুবার দিতে পারি?",
    "No — each test allows one attempt per student. If something went wrong, ask your teacher; they can remove your submission so you can try again.": "না — প্রতিটি পরীক্ষায় একজন শিক্ষার্থী একবারই অংশ নিতে পারে। কিছু গোলমাল হলে শিক্ষককে জানান; তিনি আপনার জমা সরিয়ে দিলে আবার চেষ্টা করতে পারবেন।",
    "Why can't I see the test I am looking for?": "আমি যে পরীক্ষা খুঁজছি সেটি দেখতে পাচ্ছি না কেন?",
    "A test appears only after the teacher publishes it. It can also be **not open yet** or **closed** — the dates are shown on the test card (Indian time).": "শিক্ষক প্রকাশ করলে তবেই পরীক্ষা দেখা যায়। সেটি **এখনও শুরু হয়নি** বা **বন্ধ** হয়ে থাকতেও পারে — তারিখগুলো পরীক্ষার কার্ডে (ভারতীয় সময়ে) দেওয়া থাকে।",
    "Where can I find my marks and report card?": "আমার নম্বর ও রিপোর্ট কার্ড কোথায় পাব?",
    "Under **My Report Card**, after your teacher has finalised the evaluation. Until then it shows that evaluation is pending.": "শিক্ষক মূল্যায়ন চূড়ান্ত করার পর **আমার রিপোর্ট কার্ড** পাতায়। তার আগে সেখানে দেখানো হয় যে মূল্যায়ন বাকি আছে।",
    "My name is in Bengali. Which report card should I download?": "আমার নাম বাংলায়। কোন রিপোর্ট কার্ড ডাউনলোড করব?",
    "Use the **Printable report card (HTML)**: open it and choose Print → Save as PDF. It shows Bengali letters correctly; the plain PDF may not.": "**ছাপার উপযোগী রিপোর্ট কার্ড (HTML)** নিন: খুলে Print → Save as PDF বেছে নিন। এতে বাংলা অক্ষর ঠিকভাবে দেখায়; সাধারণ PDF-এ ঠিক না-ও দেখাতে পারে।",
    "Which files can I upload with my answers?": "উত্তরের সঙ্গে কোন ধরনের ফাইল আপলোড করা যায়?",
    "Handwritten answers: PDF, PNG or JPG. Code: .py or .txt files. Each file can be up to 10 MB. Uploaded code is only stored for your teacher — it is never run.": "হাতে লেখা উত্তর: PDF, PNG বা JPG। কোড: .py বা .txt ফাইল। প্রতিটি ফাইল ১০ MB পর্যন্ত। আপলোড করা কোড শুধু শিক্ষকের জন্য রাখা হয় — কখনো চালানো হয় না।",
    "I cannot find my department's study materials.": "আমার বিভাগের অধ্যয়ন সামগ্রী খুঁজে পাচ্ছি না।",
    "Select the right department on **Home** first. Materials are kept separately for each department; if the folder is empty, your teacher has not uploaded anything yet.": "আগে **হোম** পাতায় সঠিক বিভাগ বেছে নিন। সামগ্রী প্রতিটি বিভাগের জন্য আলাদা রাখা হয়; ফোল্ডার ফাঁকা থাকলে শিক্ষক এখনও কিছু আপলোড করেননি।",
    "I forgot my password.": "আমি পাসওয়ার্ড ভুলে গেছি।",
    "Ask the administrator to reset it in **Admin Console → Faculty Accounts**. You will get a temporary password and must choose a new one at your next login.": "অ্যাডমিনিস্ট্রেটরকে **অ্যাডমিন কনসোল → শিক্ষক অ্যাকাউন্ট**-এ এটি রিসেট করতে বলুন। আপনি একটি অস্থায়ী পাসওয়ার্ড পাবেন এবং পরের লগইনে নতুন পাসওয়ার্ড দিতে হবে।",
    "How do I let a student retake a test?": "কোনো শিক্ষার্থীকে কীভাবে আবার পরীক্ষা দিতে দেব?",
    "Open **Evaluation**, choose the student's submission and use **Delete submission** in the danger zone. The student's attempt is cleared too, so they can start again.": "**মূল্যায়ন** খুলে শিক্ষার্থীর জমা বেছে নিন এবং বিপজ্জনক অংশের **জমা মুছুন** ব্যবহার করুন। শিক্ষার্থীর প্রচেষ্টাও মুছে যায়, তাই সে আবার শুরু করতে পারবে।",
    "How do I switch student login on or off?": "শিক্ষার্থী লগইন কীভাবে চালু বা বন্ধ করব?",
    "Import a class list in **Students** to switch roll-number + PIN login on. Removing the whole roster switches back to anonymous mode, where students type their own name and roll.": "**শিক্ষার্থী** পাতায় ক্লাসের তালিকা আমদানি করলে রোল নম্বর + পিন লগইন চালু হয়। পুরো তালিকা সরালে আবার বেনামি মোডে ফেরে, যেখানে শিক্ষার্থীরা নিজেরাই নাম ও রোল লেখে।",
    "Does the time limit work without a class list?": "ক্লাসের তালিকা ছাড়া কি সময়সীমা কাজ করে?",
    "Not reliably: without a class list the clock starts in the student's browser and a refresh can restart it. Import a class list to enforce time limits.": "নির্ভরযোগ্যভাবে নয়: তালিকা ছাড়া ঘড়ি শিক্ষার্থীর ব্রাউজারে শুরু হয় এবং রিফ্রেশ করলে আবার শুরু হতে পারে। সময়সীমা কার্যকর করতে ক্লাসের তালিকা আমদানি করুন।",
    "What happens to submissions if I edit or delete a question or test?": "কোনো প্রশ্ন বা পরীক্ষা বদলালে বা মুছলে জমাগুলোর কী হয়?",
    "Nothing — every submission keeps its own copy of the paper, so marks and report cards stay correct.": "কিছুই হয় না — প্রতিটি জমা নিজের প্রশ্নপত্রের কপি রাখে, তাই নম্বর ও রিপোর্ট কার্ড ঠিক থাকে।",
    "Can I upload large video lectures?": "আমি কি বড় ভিডিও লেকচার আপলোড করতে পারি?",
    "Study materials accept PDF, Word, PowerPoint, Excel, text, images and ZIP up to 25 MB per file. For videos, upload a document that contains the link.": "অধ্যয়ন সামগ্রীতে প্রতি ফাইল ২৫ MB পর্যন্ত PDF, Word, PowerPoint, Excel, টেক্সট, ছবি ও ZIP নেওয়া হয়। ভিডিওর জন্য লিংকসহ একটি নথি আপলোড করুন।",
    "I forgot the admin password.": "আমি অ্যাডমিন পাসওয়ার্ড ভুলে গেছি।",
    "Put a new value for `ADMIN_RESET_PASSWORD` in Streamlit Secrets, save, and sign in with it; then choose a new password.": "Streamlit Secrets-এ `ADMIN_RESET_PASSWORD`-এর একটি নতুন মান দিয়ে সংরক্ষণ করুন এবং তা দিয়ে লগইন করুন; তারপর নতুন পাসওয়ার্ড দিন।",
    "Is the data safe? Where is it stored?": "তথ্য কি নিরাপদ? কোথায় সংরক্ষিত থাকে?",
    "Records and files are stored in your Supabase project. Passwords and PINs are stored in scrambled form, sign-ins are locked after repeated mistakes, and automatic backups are kept. Download a backup now and then for extra safety.": "তথ্য ও ফাইল আপনার Supabase প্রকল্পে সংরক্ষিত থাকে। পাসওয়ার্ড ও পিন গোপন রূপে রাখা হয়, বারবার ভুল করলে লগইন বন্ধ হয়ে যায় এবং স্বয়ংক্রিয় ব্যাকআপ রাখা হয়। বাড়তি নিরাপত্তার জন্য মাঝে মাঝে একটি ব্যাকআপ ডাউনলোড করুন।",
    "How do backups and restore work?": "ব্যাকআপ ও পুনরুদ্ধার কীভাবে কাজ করে?",
    "A backup is made automatically when the app is used and the last one is over 24 hours old; the latest 15 are kept. Restoring replaces all records with the backup (after taking a safety copy) and needs you to type RESTORE.": "অ্যাপ ব্যবহার হলে এবং শেষ ব্যাকআপ ২৪ ঘণ্টার বেশি পুরনো হলে নিজে থেকেই ব্যাকআপ নেওয়া হয়; সর্বশেষ ১৫টি রাখা হয়। পুনরুদ্ধার করলে (নিরাপত্তা-কপি নেওয়ার পর) সব তথ্য ব্যাকআপের তথ্য দিয়ে বদলে যায়, আর তার জন্য RESTORE লিখতে হয়।",
    "📖 How to use this portal — step by step": "📖 পোর্টাল ব্যবহারের ধাপে ধাপে নির্দেশিকা",
    "I am a…": "আমি একজন…",
    "Student": "শিক্ষার্থী",
    "Teacher": "শিক্ষক",
    "Administrator": "অ্যাডমিনিস্ট্রেটর",
    "Parent / Other": "অভিভাবক / অন্য",
    "More answers are in ❓ FAQ.": "আরও উত্তর ❓ প্রশ্নোত্তর (FAQ) পাতায়।",
    "❓ FAQ": "❓ প্রশ্নোত্তর (FAQ)",
    "⭐ Reviews": "⭐ রিভিউ",
    "❓ Frequently Asked Questions": "❓ সচরাচর জিজ্ঞাসিত প্রশ্ন (FAQ)",
    "Quick answers for students, teachers and administrators": "শিক্ষার্থী, শিক্ষক ও অ্যাডমিনিস্ট্রেটরদের জন্য দ্রুত উত্তর",
    "Search the questions": "প্রশ্ন খুঁজুন",
    "No question matches your search.": "আপনার খোঁজের সঙ্গে কোনো প্রশ্ন মেলেনি।",
    "Still stuck? Please ask your department teacher, or write a review with your question.": "তবুও সমস্যা থাকলে বিভাগের শিক্ষককে জিজ্ঞাসা করুন, অথবা প্রশ্নসহ একটি রিভিউ লিখুন।",
    "⭐ Reviews & Feedback": "⭐ রিভিউ ও মতামত",
    "Share your experience with the portal — your review helps us improve it": "পোর্টাল ব্যবহারের অভিজ্ঞতা জানান — আপনার রিভিউ আমাদের উন্নতি করতে সাহায্য করে",
    "Average rating": "গড় রেটিং",
    "Total reviews": "মোট রিভিউ",
    "No reviews yet — be the first to write one!": "এখনও কোনো রিভিউ নেই — প্রথম রিভিউটি আপনিই লিখুন!",
    "#### ✍️ Write a review": "#### ✍️ একটি রিভিউ লিখুন",
    "Your name (optional)": "আপনার নাম (ঐচ্ছিক)",
    "Department (optional)": "বিভাগ (ঐচ্ছিক)",
    "Not specified": "উল্লেখ নেই",
    "Your rating": "আপনার রেটিং",
    "Your review": "আপনার রিভিউ",
    "What worked well? What can be improved?": "কী ভালো লেগেছে? কী উন্নত করা যায়?",
    "📨 Submit review": "📨 রিভিউ জমা দিন",
    "Maximum 600 characters. Please be respectful — reviews are public.": "সর্বোচ্চ ৬০০টি অক্ষর। অনুগ্রহ করে ভদ্রভাবে লিখুন — রিভিউ সবার জন্য দৃশ্যমান।",
    "Please write a short comment (at least 5 characters).": "অনুগ্রহ করে একটি ছোট মন্তব্য লিখুন (কমপক্ষে ৫টি অক্ষর)।",
    "Please wait a few minutes before posting another review.": "আরেকটি রিভিউ দেওয়ার আগে কয়েক মিনিট অপেক্ষা করুন।",
    "Thank you! Your review has been added.": "ধন্যবাদ! আপনার রিভিউ যোগ হয়েছে।",
    "Anonymous": "বেনামি",
    "🗑️ Delete review": "🗑️ রিভিউ মুছুন",
    "Review deleted.": "রিভিউ মুছে ফেলা হয়েছে।",
    "Show more reviews": "আরও রিভিউ দেখান",
    "© {0} {1}. All rights reserved.": "© {0} {1}। সর্বস্বত্ব সংরক্ষিত।",
    "Developed and maintained by {0}, {1}.": "উন্নয়ন ও রক্ষণাবেক্ষণ: {0}, {1}।",
    "© {0} {1}": "© {0} {1}",
    "Dr. Kisor Mukhopadhyay": "ড. কিশোর মুখোপাধ্যায়",
    "Associate Professor, Department of Physics": "সহযোগী অধ্যাপক, পদার্থবিদ্যা বিভাগ",
    "🎓 Student Login": "🎓 শিক্ষার্থী লগইন",
    "Department of {0} — sign in with your roll number and PIN": "{0} বিভাগ — রোল নম্বর ও পিন দিয়ে লগইন করুন",
    "Your class teacher gives you a roll number and a 6-digit PIN. Ask them if you have forgotten the PIN.": "আপনার শিক্ষক আপনাকে একটি রোল নম্বর ও ৬ সংখ্যার পিন দেবেন। পিন ভুলে গেলে তাঁকে জানান।",
    "Department of {0} — choose a test to begin": "{0} বিভাগ — শুরু করতে একটি পরীক্ষা বেছে নিন",
    "**Name:** {0}  ·  **Roll No.:** {1}": "**নাম:** {0}  ·  **রোল নং:** {1}",
    "🔄 Back to the test list": "🔄 পরীক্ষার তালিকায় ফিরে যান",
    "{0} · Roll {1}": "{0} · রোল {1}",
    "PIN": "পিন",
    "🔓 Login": "🔓 লগইন",
    "Opens: {0}": "শুরু: {0}",
    "Closes: {0}": "শেষ: {0}",
    "No tests have been published for this department yet. Please check back later.": "এই বিভাগে এখনও কোনো পরীক্ষা প্রকাশিত হয়নি। পরে আবার দেখুন।",
    "Signed in as **{0}** (Roll {1})": "লগইন করেছেন: **{0}** (রোল {1})",
    "⏰ Your time for this test is over.": "⏰ এই পরীক্ষার জন্য আপনার সময় শেষ।",
    "Unanswered question(s): {0}. You may still submit, but unanswered questions get zero.": "উত্তর দেওয়া হয়নি: {0}। তবু জমা দিতে পারেন, কিন্তু উত্তর না দেওয়া প্রশ্নে শূন্য পাবেন।",
    "Your login session expired. Please sign in again — your answers are still here.": "আপনার লগইন সেশন শেষ হয়েছে। আবার লগইন করুন — আপনার উত্তরগুলো এখানেই আছে।",
    "A submission already exists for this roll number in this test. Please contact your faculty if this is a mistake.": "এই পরীক্ষায় এই রোল নম্বরে আগেই একটি জমা আছে। ভুল হয়ে থাকলে শিক্ষকের সঙ্গে যোগাযোগ করুন।",
    "⏰ Time was up, so your answers were submitted automatically.": "⏰ সময় শেষ হয়ে যাওয়ায় আপনার উত্তর স্বয়ংক্রিয়ভাবে জমা হয়েছে।",
    "⚠️ This submission arrived after the deadline and has been marked as late.": "⚠️ এই জমা শেষ সময়ের পরে এসেছে, তাই এটি দেরিতে জমা হিসেবে চিহ্নিত হয়েছে।",
    "Your result will appear under **My Report Card** after your teacher finishes the evaluation.": "শিক্ষক মূল্যায়ন শেষ করলে আপনার ফলাফল **আমার রিপোর্ট কার্ড** পাতায় দেখা যাবে।",
    "Assessment: {0}": "মূল্যায়ন: {0}",
    "You have not submitted any test yet.": "আপনি এখনও কোনো পরীক্ষা জমা দেননি।",
    "Tests evaluated": "মূল্যায়িত পরীক্ষা",
    "Best score": "সর্বোচ্চ ফল",
    "Choose a report card": "একটি রিপোর্ট কার্ড বেছে নিন",
    "{0} question(s)": "{0}টি প্রশ্ন",
    "Total marks: {0:.1f}": "মোট নম্বর: {0:.1f}",
    "**Your progress across tests (%)**": "**বিভিন্ন পরীক্ষায় আপনার অগ্রগতি (%)**",
    "Time limit: {0} min": "সময়সীমা: {0} মিনিট",
    "✅ You have already submitted this test.": "✅ আপনি এই পরীক্ষা ইতিমধ্যে জমা দিয়েছেন।",
    "🕒 This test has not opened yet.": "🕒 এই পরীক্ষা এখনও শুরু হয়নি।",
    "🔒 This test is closed.": "🔒 এই পরীক্ষা বন্ধ হয়ে গেছে।",
    "▶️ Resume test": "▶️ পরীক্ষা চালিয়ে যান",
    "▶️ Start test": "▶️ পরীক্ষা শুরু করুন",
    "All dates and times are in {0}.": "সব তারিখ ও সময় {0} সময় অনুযায়ী।",
    "Test title": "পরীক্ষার নাম",
    "Instructions for students (optional)": "শিক্ষার্থীদের জন্য নির্দেশাবলি (ঐচ্ছিক)",
    "Questions in this test": "এই পরীক্ষার প্রশ্নসমূহ",
    "Set an opening time": "শুরুর সময় নির্ধারণ করুন",
    "Set a closing time": "শেষের সময় নির্ধারণ করুন",
    "Time limit in minutes (0 = no time limit)": "মিনিটে সময়সীমা (0 = সময়সীমা নেই)",
    "Shuffle the order of questions": "প্রশ্নের ক্রম এলোমেলো করুন",
    "Shuffle the options of MCQs": "MCQ-এর বিকল্পগুলো এলোমেলো করুন",
    "Publish (visible to students)": "প্রকাশ করুন (শিক্ষার্থীরা দেখতে পাবে)",
    "💾 Save test": "💾 পরীক্ষা সংরক্ষণ করুন",
    "🧪 Tests": "🧪 পরীক্ষা",
    "Department of {0} — schedule tests, set time limits and choose their questions": "{0} বিভাগ — পরীক্ষার সময়সূচি, সময়সীমা ও প্রশ্ন নির্ধারণ করুন",
    "Add questions in the Question Creator first — a test is made from the question bank.": "আগে প্রশ্ন তৈরি পাতায় প্রশ্ন যোগ করুন — পরীক্ষা প্রশ্নভান্ডার থেকে তৈরি হয়।",
    "e.g. Internal Assessment 1": "যেমন: অভ্যন্তরীণ মূল্যায়ন ১",
    "Opens on": "শুরুর তারিখ",
    "Opening time": "শুরুর সময়",
    "Closes on": "শেষের তারিখ",
    "Closing time": "শেষের সময়",
    "There is no student roster yet, so a student could restart the timer by refreshing the page. Import a class list (👥 Students) to enforce the time limit.": "এখনও কোনো শিক্ষার্থী তালিকা নেই, তাই পাতা রিফ্রেশ করে শিক্ষার্থী টাইমার আবার শুরু করতে পারে। সময়সীমা কার্যকর করতে ক্লাসের তালিকা আমদানি করুন (👥 শিক্ষার্থী)।",
    "➕ Create test": "➕ পরীক্ষা তৈরি করুন",
    "📋 Manage tests": "📋 পরীক্ষা পরিচালনা",
    "Select test": "পরীক্ষা বেছে নিন",
    "🗑️ Delete test": "🗑️ পরীক্ষা মুছুন",
    "Deleting a test does not delete the answers students already submitted.": "পরীক্ষা মুছলেও শিক্ষার্থীদের আগে জমা দেওয়া উত্তর মুছে যায় না।",
    "Please give the test a title.": "পরীক্ষার একটি নাম দিন।",
    "No tests yet. Create one in the first tab — until then students see one general test with all questions.": "এখনও কোনো পরীক্ষা নেই। প্রথম ট্যাবে একটি তৈরি করুন — তার আগে শিক্ষার্থীরা সব প্রশ্ন নিয়ে একটি সাধারণ পরীক্ষা দেখবে।",
    "Select at least one question.": "অন্তত একটি প্রশ্ন বেছে নিন।",
    "The closing time must be after the opening time.": "শেষের সময় শুরুর সময়ের পরে হতে হবে।",
    "🔑 Write down or download these PINs NOW. They are stored only in scrambled form and cannot be shown again (you can always generate a new PIN for a student).": "🔑 এই পিনগুলো এখনই লিখে রাখুন বা ডাউনলোড করুন। এগুলো শুধু গোপন রূপে সংরক্ষিত থাকে, আর দেখানো যাবে না (যেকোনো সময় শিক্ষার্থীর জন্য নতুন পিন তৈরি করা যায়)।",
    "📥 Download PIN sheet (CSV)": "📥 পিন তালিকা ডাউনলোড করুন (CSV)",
    "✅ I have saved the PINs — clear them from the screen": "✅ আমি পিনগুলো সংরক্ষণ করেছি — পর্দা থেকে সরিয়ে দিন",
    "👥 Student Roster & Logins": "👥 শিক্ষার্থী তালিকা ও লগইন",
    "Department of {0} — class list with roll numbers and private PINs": "{0} বিভাগ — রোল নম্বর ও ব্যক্তিগত পিনসহ ক্লাসের তালিকা",
    "Student login is ON: {0} student(s) on the roster. Only they can take tests here.": "শিক্ষার্থী লগইন চালু: তালিকায় {0} জন শিক্ষার্থী আছে। শুধু তারাই এখানে পরীক্ষা দিতে পারবে।",
    "No roster yet — students type their own name and roll number. Import a class list to switch on roll-number + PIN login (this also enforces one attempt per student and test time limits).": "এখনও কোনো তালিকা নেই — শিক্ষার্থীরা নিজেরাই নাম ও রোল নম্বর লেখে। রোল নম্বর + পিন দিয়ে লগইন চালু করতে ক্লাসের তালিকা আমদানি করুন (এতে প্রতি পরীক্ষায় একজন একবারই অংশ নিতে পারবে এবং সময়সীমাও কার্যকর হবে)।",
    "📥 Import class list": "📥 ক্লাসের তালিকা আমদানি করুন",
    "👥 Students": "👥 শিক্ষার্থী",
    "Columns: roll, name, and optionally semester. A header row is recommended.": "কলাম: roll, name এবং ঐচ্ছিকভাবে semester। প্রথম সারিতে শিরোনাম রাখা ভালো।",
    "📄 Download CSV template": "📄 CSV টেমপ্লেট ডাউনলোড করুন",
    "Upload class list (CSV)": "ক্লাসের তালিকা আপলোড করুন (CSV)",
    "…or paste it here (one student per line: roll, name, semester)": "…অথবা এখানে পেস্ট করুন (প্রতি লাইনে একজন: roll, name, semester)",
    "Also generate new PINs for students who are already on the roster": "তালিকায় আগে থেকে থাকা শিক্ষার্থীদের জন্যও নতুন পিন তৈরি করুন",
    "📥 Import students": "📥 শিক্ষার্থী আমদানি করুন",
    "The roster is empty.": "তালিকা ফাঁকা।",
    "#### ➕ Add one student": "#### ➕ একজন শিক্ষার্থী যোগ করুন",
    "Add student": "শিক্ষার্থী যোগ করুন",
    "Removing the whole roster switches this department back to anonymous mode (students type their own name and roll).": "পুরো তালিকা সরালে এই বিভাগ আবার বেনামি মোডে ফিরে যাবে (শিক্ষার্থীরা নিজেরাই নাম ও রোল লিখবে)।",
    "🗑️ Remove the whole roster": "🗑️ পুরো তালিকা সরান",
    "No students found. Check the columns and try again.": "কোনো শিক্ষার্থী পাওয়া যায়নি। কলামগুলো দেখে আবার চেষ্টা করুন।",
    "Imported: {0} new, {1} updated.": "আমদানি হয়েছে: {0} জন নতুন, {1} জন হালনাগাদ।",
    "Select student": "শিক্ষার্থী বেছে নিন",
    "🔑 Generate new PIN": "🔑 নতুন পিন তৈরি করুন",
    "🗑️ Remove student": "🗑️ শিক্ষার্থী সরান",
    "Enter a roll number and a name (a student with this roll may already exist).": "রোল নম্বর ও নাম লিখুন (এই রোলের শিক্ষার্থী হয়তো আগেই আছে)।",
    "Creating logins…": "লগইন তৈরি হচ্ছে…",
    "Search roll or name": "রোল বা নাম খুঁজুন",
    "##### 🛟 Automatic backups & restore": "##### 🛟 স্বয়ংক্রিয় ব্যাকআপ ও পুনরুদ্ধার",
    "A backup is made automatically when someone uses the app and the newest one is older than {0} hours. The latest {1} are kept. Backups contain all records (not uploaded files).": "কেউ অ্যাপ ব্যবহার করলে এবং সর্বশেষ ব্যাকআপ {0} ঘণ্টার চেয়ে পুরনো হলে নিজে থেকেই ব্যাকআপ নেওয়া হয়। সর্বশেষ {1}টি রাখা হয়। ব্যাকআপে সব তথ্য থাকে (আপলোড করা ফাইল নয়)।",
    "💾 Back up now": "💾 এখনই ব্যাকআপ নিন",
    "Latest backup: **{0}** ({1})": "সর্বশেষ ব্যাকআপ: **{0}** ({1})",
    "Backup created.": "ব্যাকআপ তৈরি হয়েছে।",
    "Select a backup": "একটি ব্যাকআপ বেছে নিন",
    "📥 Download this backup (JSON)": "📥 এই ব্যাকআপ ডাউনলোড করুন (JSON)",
    "Restoring REPLACES all current records (accounts, questions, tests, submissions…) with the backup. A safety copy of the current data is made first.": "পুনরুদ্ধার করলে বর্তমান সব তথ্য (অ্যাকাউন্ট, প্রশ্ন, পরীক্ষা, জমা…) ব্যাকআপের তথ্য দিয়ে বদলে যাবে। তার আগে বর্তমান তথ্যের একটি নিরাপত্তা-কপি রাখা হয়।",
    "Type RESTORE to confirm": "নিশ্চিত করতে RESTORE লিখুন",
    "♻️ Restore this backup": "♻️ এই ব্যাকআপ পুনরুদ্ধার করুন",
    "Restored {0} records.": "{0}টি তথ্য পুনরুদ্ধার হয়েছে।",
    "Type RESTORE (capital letters) to confirm.": "নিশ্চিত করতে বড় হাতের অক্ষরে RESTORE লিখুন।",
    "Test": "পরীক্ষা",
    "⚠️ Late submission — it arrived after the deadline.": "⚠️ দেরিতে জমা — শেষ সময়ের পরে এসেছে।",
    "⏰ Auto-submitted when the time limit ended.": "⏰ সময়সীমা শেষ হওয়ায় স্বয়ংক্রিয়ভাবে জমা হয়েছে।",
    "All tests": "সব পরীক্ষা",
    "📉 Test Comparison": "📉 পরীক্ষার তুলনা",
    "Comparison appears once two or more tests have finalised results.": "দুই বা তার বেশি পরীক্ষার চূড়ান্ত ফল হলে তুলনা দেখা যাবে।",
    "**Average score per test (%)**": "**পরীক্ষা অনুযায়ী গড় নম্বর (%)**",
    "🚪 Student logout": "🚪 শিক্ষার্থী লগআউট",
    "Enter both roll number and PIN.": "রোল নম্বর ও পিন দুটিই লিখুন।",
    "Invalid roll number or PIN.": "রোল নম্বর বা পিন ভুল।",
    "¼ of the question's marks": "প্রশ্নের নম্বরের ¼ অংশ",
    "⅓ of the question's marks": "প্রশ্নের নম্বরের ⅓ অংশ",
    "½ of the question's marks": "প্রশ্নের নম্বরের ½ অংশ",
    "Draft": "খসড়া",
    "Scheduled": "নির্ধারিত",
    "Open": "চালু",
    "Closed": "বন্ধ",
    "Test saved.": "পরীক্ষা সংরক্ষিত হয়েছে।",
    "Test updated.": "পরীক্ষা হালনাগাদ হয়েছে।",
    "Test deleted.": "পরীক্ষা মুছে ফেলা হয়েছে।",
    "General Assessment": "সাধারণ মূল্যায়ন",
    "Status": "অবস্থা",
    "Opens": "শুরু",
    "Closes": "শেষ",
    "Minutes": "মিনিট",
    "Students": "শিক্ষার্থীর সংখ্যা",
    "Name": "নাম",
    "Added": "যোগের তারিখ",
    "Submitted": "জমার সময়",
    "📚 Study Materials": "📚 অধ্যয়ন সামগ্রী",
    "📤 Upload Materials": "📤 সামগ্রী আপলোড",
    "📚 Study Materials & Syllabus": "📚 পাঠ্যসূচি ও অধ্যয়ন সামগ্রী",
    "Department of {0} — pick a folder, choose a material and download": "{0} বিভাগ — ফোল্ডার বেছে নিন, সামগ্রী নির্বাচন করুন ও ডাউনলোড করুন",
    "No study materials have been uploaded for this department yet. Please check back later.": "এই বিভাগের জন্য এখনও কোনো অধ্যয়ন সামগ্রী আপলোড করা হয়নি। পরে আবার দেখুন।",
    "Folder": "ফোল্ডার",
    "All folders": "সব ফোল্ডার",
    "All semesters": "সব সেমিস্টার",
    "Semester": "সেমিস্টার",
    "General": "সাধারণ",
    "Semester {0}": "সেমিস্টার {0}",
    "Search title or subject": "শিরোনাম বা বিষয় খুঁজুন",
    "{0} material(s) found": "{0}টি সামগ্রী পাওয়া গেছে",
    "Nothing matches your filters.": "আপনার বাছাইয়ের সঙ্গে কিছু মিলছে না।",
    "Title": "শিরোনাম",
    "Subject / Paper": "বিষয় / পেপার",
    "Size": "আকার",
    "Uploaded": "আপলোডের তারিখ",
    "ID": "আইডি",
    "Choose a material to download": "ডাউনলোডের জন্য সামগ্রী বেছে নিন",
    "📁 {0} › {1}": "📁 {0} › {1}",
    "**Subject / Paper:** {0}": "**বিষয় / পেপার:** {0}",
    "Uploaded by {0} on {1} · {2}": "{0} আপলোড করেছেন {1} তারিখে · {2}",
    "⬇️ Download {0}": "⬇️ {0} ডাউনলোড করুন",
    "Syllabus": "পাঠ্যসূচি (সিলেবাস)",
    "Lecture Notes": "লেকচার নোট",
    "Previous Year Questions": "আগের বছরের প্রশ্নপত্র",
    "Assignments / Question Banks": "অ্যাসাইনমেন্ট / প্রশ্নভান্ডার",
    "Reference Books & Other": "রেফারেন্স বই ও অন্যান্য",
    "📤 Upload Study Materials": "📤 অধ্যয়ন সামগ্রী আপলোড",
    "Department of {0} — add syllabus, notes and other materials to this department's folders": "{0} বিভাগ — এই বিভাগের ফোল্ডারে সিলেবাস, নোট ও অন্যান্য সামগ্রী যোগ করুন",
    "Uploaded {0} file(s) to the “{1}” folder.": "“{1}” ফোল্ডারে {0}টি ফাইল আপলোড হয়েছে।",
    "📤 Upload": "📤 আপলোড",
    "🗂️ Manage uploaded files": "🗂️ আপলোড করা ফাইল পরিচালনা",
    "Files are saved only in the {0} department's own folders — other departments never see them.": "ফাইলগুলো শুধু {0} বিভাগের নিজস্ব ফোল্ডারে সংরক্ষিত হয় — অন্য বিভাগ এগুলো কখনো দেখতে পায় না।",
    "Folder (category)": "ফোল্ডার (ধরন)",
    "Title (optional if you upload several files)": "শিরোনাম (একাধিক ফাইল দিলে ঐচ্ছিক)",
    "Subject / Paper (optional)": "বিষয় / পেপার (ঐচ্ছিক)",
    "e.g. Mechanics · PHYS-101": "যেমন: বলবিদ্যা · PHYS-101",
    "Description (optional)": "বিবরণ (ঐচ্ছিক)",
    "Choose file(s) to upload": "আপলোডের জন্য ফাইল বেছে নিন",
    "⬆️ Upload": "⬆️ আপলোড করুন",
    "Allowed: PDF, Word, PowerPoint, Excel, text, images, ZIP · max {0} MB per file": "অনুমোদিত: PDF, Word, PowerPoint, Excel, টেক্সট, ছবি, ZIP · প্রতি ফাইল সর্বোচ্চ {0} MB",
    "Please choose at least one file.": "অন্তত একটি ফাইল বেছে নিন।",
    "'{0}': file type not allowed.": "'{0}': এই ধরনের ফাইল অনুমোদিত নয়।",
    "'{0}' is larger than {1} MB and was skipped.": "'{0}' ফাইলটি {1} MB-এর চেয়ে বড়, তাই বাদ দেওয়া হয়েছে।",
    "No materials uploaded yet.": "এখনও কোনো সামগ্রী আপলোড করা হয়নি।",
    "Files in this department": "এই বিভাগের ফাইল",
    "Select material": "সামগ্রী বেছে নিন",
    "To move a file to another folder, delete it and upload it again.": "অন্য ফোল্ডারে সরাতে ফাইলটি মুছে আবার আপলোড করুন।",
    "💾 Save changes": "💾 পরিবর্তন সংরক্ষণ করুন",
    "Title cannot be empty.": "শিরোনাম ফাঁকা রাখা যাবে না।",
    "Updated.": "হালনাগাদ হয়েছে।",
    "Deleted.": "মুছে ফেলা হয়েছে।",
    "🖨️ Printable report card — English + বাংলা (HTML)": "🖨️ ছাপার উপযোগী রিপোর্ট কার্ড — English + বাংলা (HTML)",
    "Use the HTML version if the name or remarks are in Bengali: open it, then Print → Save as PDF.": "নাম বা মন্তব্য বাংলায় থাকলে HTML সংস্করণটি ব্যবহার করুন: খুলে Print → Save as PDF করুন।",
    "**Faculty accounts in {0}:** {1}": "**{0} বিভাগের শিক্ষক অ্যাকাউন্ট:** {1}",
    "none yet": "এখনও নেই",
    "Preview not available for this file (it will still be submitted).": "এই ফাইলের প্রিভিউ দেখানো যাচ্ছে না (তবু এটি জমা হবে)।",
    "Preview not available — use the download button.": "প্রিভিউ দেখানো যাচ্ছে না — ডাউনলোড বোতাম ব্যবহার করুন।",
    "Q{0} · {1:.1f} marks · {2}": "প্রশ্ন {0} · {1:.1f} নম্বর · {2}",
    "MCQ": "বহুনির্বাচনী", "SHORT": "সংক্ষিপ্ত", "LONG": "দীর্ঘ", "CODE": "কোড",
    "Jhorehat, Andul-Mouri, Howrah, West Bengal - 711302": "ঝোড়হাট, আন্দুল-মৌড়ি, হাওড়া, পশ্চিমবঙ্গ - ৭১১৩০২",
    "⚙️ My Account": "⚙️ আমার অ্যাকাউন্ট",
    "Signed in as **{0}** · role: {1}": "লগইন করেছেন: **{0}** · ভূমিকা: {1}",
    "🚪 Sign Out": "🚪 লগ আউট",
    "You are using a temporary password. Set a new one to unlock the dashboards.": "আপনি একটি অস্থায়ী পাসওয়ার্ড ব্যবহার করছেন। ড্যাশবোর্ড খুলতে একটি নতুন পাসওয়ার্ড দিন।",
    "Current password": "বর্তমান পাসওয়ার্ড",
    "New password (min {0} chars, letters + digits)": "নতুন পাসওয়ার্ড (কমপক্ষে {0}টি অক্ষর, অক্ষর + সংখ্যা)",
    "Repeat new password": "নতুন পাসওয়ার্ড আবার লিখুন",
    "🔑 Change Password": "🔑 পাসওয়ার্ড পরিবর্তন করুন",
    "The new passwords do not match.": "নতুন পাসওয়ার্ড দুটি মিলছে না।",
    "🛡️ Administrator Console": "🛡️ অ্যাডমিনিস্ট্রেটর কনসোল",
    "Manage departmental faculty credentials": "বিভাগীয় শিক্ষকদের লগইন তথ্য পরিচালনা করুন",
    "👥 Faculty Accounts": "👥 শিক্ষক অ্যাকাউন্ট",
    "🧾 Audit Log": "🧾 অডিট লগ",
    "🗄️ Storage & Backup": "🗄️ সংরক্ষণ ও ব্যাকআপ",
    "Department": "বিভাগ",
    "#### ➕ Create faculty account": "#### ➕ শিক্ষক অ্যাকাউন্ট তৈরি করুন",
    "Most recent security events first (logins, failures, lockouts, password changes, finalised evaluations).": "সাম্প্রতিক নিরাপত্তা ঘটনা আগে দেখানো হচ্ছে (লগইন, ব্যর্থ চেষ্টা, লকআউট, পাসওয়ার্ড পরিবর্তন, চূড়ান্ত মূল্যায়ন)।",
    "🔌 Test / initialise storage connection": "🔌 সংরক্ষণ সংযোগ পরীক্ষা / প্রস্তুত করুন",
    "##### 💾 Backup": "##### 💾 ব্যাকআপ",
    "Exports all records (accounts, questions, submissions, marks, audit log) as one JSON file. Uploaded files and report PDFs are not included — keep that file somewhere safe and export regularly.": "সব তথ্য (অ্যাকাউন্ট, প্রশ্ন, জমা, নম্বর, অডিট লগ) একটি JSON ফাইলে সংরক্ষণ করা হয়। আপলোড করা ফাইল ও রিপোর্ট কার্ড PDF এতে থাকে না — ফাইলটি নিরাপদ জায়গায় রাখুন এবং নিয়মিত ব্যাকআপ নিন।",
    "Prepare backup file": "ব্যাকআপ ফাইল তৈরি করুন",
    "Username": "ইউজারনেম",
    "Temporary password": "অস্থায়ী পাসওয়ার্ড",
    "Create account": "অ্যাকাউন্ট তৈরি করুন",
    "#### 🔄 Reset password / remove": "#### 🔄 পাসওয়ার্ড রিসেট / অ্যাকাউন্ট মুছুন",
    "Account": "অ্যাকাউন্ট",
    "Storage backend: **{0}** — data survives restarts.": "সংরক্ষণ ব্যবস্থা: **{0}** — অ্যাপ রিস্টার্ট হলেও তথ্য থেকে যাবে।",
    "Storage backend: **local disk**. On Streamlit Cloud this is erased whenever the app restarts. Add SUPABASE_URL and SUPABASE_SERVICE_KEY to Secrets to make data permanent.": "সংরক্ষণ ব্যবস্থা: **লোকাল ডিস্ক**। Streamlit Cloud-এ অ্যাপ রিস্টার্ট হলে এটি মুছে যায়। তথ্য স্থায়ী করতে Secrets-এ SUPABASE_URL ও SUPABASE_SERVICE_KEY যোগ করুন।",
    "One-time Supabase setup SQL (SQL Editor → New query → Run)": "এককালীন Supabase সেটআপ SQL (SQL Editor → New query → Run)",
    "📥 Download backup (JSON)": "📥 ব্যাকআপ ডাউনলোড করুন (JSON)",
    "The teacher must change it at first login.": "শিক্ষককে প্রথমবার লগইনের সময় এটি বদলাতে হবে।",
    "New temporary password": "নতুন অস্থায়ী পাসওয়ার্ড",
    "Reset password": "পাসওয়ার্ড রিসেট করুন",
    "🗑️ Delete account": "🗑️ অ্যাকাউন্ট মুছুন",
    "Created `{0}`.": "`{0}` তৈরি হয়েছে।",
    "Password reset; teacher must change it at next login.": "পাসওয়ার্ড রিসেট হয়েছে; শিক্ষককে পরের লগইনে এটি বদলাতে হবে।",
    "Submissions": "জমা",
    "Evaluated": "মূল্যায়িত",
    "Average": "গড়",
    "Highest": "সর্বোচ্চ",
    "Pass rate": "পাসের হার",
    "##### 🧭 Evaluation progress": "##### 🧭 মূল্যায়নের অগ্রগতি",
    "**Departmental progress summary**": "**বিভাগীয় অগ্রগতির সারসংক্ষেপ**",
    "📊 Performance Analytics": "📊 ফলাফল বিশ্লেষণ",
    "Scores, distributions and progress — restricted to faculty": "নম্বর, বণ্টন ও অগ্রগতি — শুধুমাত্র শিক্ষকদের জন্য",
    "No submissions in this department yet.": "এই বিভাগে এখনও কোনো জমা পড়েনি।",
    "{0} of {1} submissions finalised": "{1}টির মধ্যে {0}টি জমা চূড়ান্ত হয়েছে",
    "Analytics appear once at least one evaluation is finalised.": "অন্তত একটি মূল্যায়ন চূড়ান্ত হলে বিশ্লেষণ দেখা যাবে।",
    "📈 Score Distribution": "📈 নম্বর বণ্টন",
    "🧩 Question Analysis": "🧩 প্রশ্ন বিশ্লেষণ",
    "🏅 Student Records": "🏅 শিক্ষার্থীদের ফলাফল",
    "**Score distribution (% bands)**": "**নম্বর বণ্টন (শতাংশের ভাগ)**",
    "Median {0:.1f}% · Std. deviation {1:.1f} · Lowest {2:.1f}%": "মধ্যমা {0:.1f}% · পরিমিত ব্যবধান {1:.1f} · সর্বনিম্ন {2:.1f}%",
    "**Average score per question (%)** — low bars flag difficult or poorly-taught topics": "**প্রশ্নভিত্তিক গড় নম্বর (%)** — কম মান কঠিন বা ঠিকমতো না বোঝানো বিষয় নির্দেশ করে",
    "**Average by question type (%)**": "**প্রশ্নের ধরন অনুযায়ী গড় (%)**",
    "**🏆 Top performers**": "**🏆 সেরা ফলাফল**",
    "**🚨 Needs attention (below pass mark)**": "**🚨 বিশেষ মনোযোগ প্রয়োজন (পাস নম্বরের নিচে)**",
    "**All finalised results**": "**সব চূড়ান্ত ফলাফল**",
    "📥 Download results (CSV)": "📥 ফলাফল ডাউনলোড করুন (CSV)",
    "**Average score by department (%)**": "**বিভাগ অনুযায়ী গড় নম্বর (%)**",
    "**Evaluation progress by department (%)**": "**বিভাগ অনুযায়ী মূল্যায়নের অগ্রগতি (%)**",
    "**Grade distribution**": "**গ্রেড বণ্টন**",
    "**Submissions per day**": "**দৈনিক জমার সংখ্যা**",
    "Everyone has passed 🎉": "সবাই পাস করেছে 🎉",
    "🌐 All Departments": "🌐 সব বিভাগ",
    "#### ➕ Add New Question": "#### ➕ নতুন প্রশ্ন যোগ করুন",
    "Question Type": "প্রশ্নের ধরন",
    "Question No.": "প্রশ্ন নং",
    "Identifier / Topic tag (optional)": "শনাক্তকারী / বিষয়ের ট্যাগ (ঐচ্ছিক)",
    "Max Marks": "পূর্ণমান",
    "Question Prompt": "প্রশ্ন",
    "💾 Save Question to Bank": "💾 প্রশ্নভান্ডারে সংরক্ষণ করুন",
    "#### 📚 Question Bank": "#### 📚 প্রশ্নভান্ডার",
    "Questions": "প্রশ্নসংখ্যা",
    "Total Marks": "মোট নম্বর",
    "MCQs": "বহুনির্বাচনী প্রশ্ন",
    "#### ✏️ Modify or Remove a Question": "#### ✏️ প্রশ্ন সম্পাদনা বা মুছে ফেলুন",
    "Edits never change submissions already made — each submission keeps its own copy of the paper.": "সম্পাদনা করলেও আগের জমা বদলায় না — প্রতিটি জমা নিজের প্রশ্নপত্রের কপি রাখে।",
    "Select question": "প্রশ্ন বেছে নিন",
    "#### 📄 Smart PDF / Scanned Image Importer": "#### 📄 স্মার্ট PDF / স্ক্যান করা ছবি থেকে প্রশ্ন আমদানি",
    "Upload Question Paper": "প্রশ্নপত্র আপলোড করুন",
    "Marks per imported question": "আমদানি করা প্রতিটি প্রশ্নের নম্বর",
    "Import as type": "যে ধরনের প্রশ্ন হিসেবে আমদানি হবে",
    "✍️ Question Creator Studio": "✍️ প্রশ্ন তৈরির স্টুডিও",
    "{0} — numbering, weightage, editing and import": "{0} — প্রশ্নের ক্রম, নম্বর নির্ধারণ, সম্পাদনা ও আমদানি",
    "Printed on the paper and report card, e.g. 1, 2a, Q3": "প্রশ্নপত্র ও রিপোর্ট কার্ডে ছাপা হবে, যেমন 1, 2a, Q3",
    "e.g. Unit 2 – Kinematics · CO3": "যেমন: ইউনিট ২ – গতিবিদ্যা · CO3",
    "Enter question text…": "প্রশ্ন লিখুন…",
    "No questions yet — add the first one above.": "এখনও কোনো প্রশ্ন নেই — উপরে প্রথম প্রশ্নটি যোগ করুন।",
    "Identifier / Topic": "শনাক্তকারী / বিষয়",
    "Prompt": "প্রশ্ন",
    "Correct option / model answer / rubric": "সঠিক উত্তর / আদর্শ উত্তর / মূল্যায়ন নির্দেশিকা",
    "🔄 Update": "🔄 হালনাগাদ করুন",
    "Confirm deletion": "মুছে ফেলা নিশ্চিত করুন",
    "🗑️ Delete": "🗑️ মুছুন",
    "Extracting and structuring text…": "লেখা বের করে সাজানো হচ্ছে…",
    "Option A": "বিকল্প A",
    "Option B": "বিকল্প B",
    "Option C": "বিকল্প C",
    "Option D": "বিকল্প D",
    "Correct Option": "সঠিক বিকল্প",
    "💡 Type at least 2 options above to activate the correct-option selector.": "💡 সঠিক বিকল্প বাছাই চালু করতে উপরে কমপক্ষে ২টি বিকল্প লিখুন।",
    "Reference solution / marking rubric": "আদর্শ সমাধান / নম্বর প্রদানের নির্দেশিকা",
    "Model answer / evaluation guidelines": "আদর্শ উত্তর / মূল্যায়ন নির্দেশিকা",
    "Question prompt cannot be empty.": "প্রশ্ন ফাঁকা রাখা যাবে না।",
    "Options (one per line)": "বিকল্পসমূহ (প্রতি লাইনে একটি)",
    "Number and prompt are required.": "প্রশ্ন নং ও প্রশ্ন আবশ্যক।",
    "Tick **Confirm deletion** first.": "আগে **মুছে ফেলা নিশ্চিত করুন** টিক দিন।",
    "🚀 Process & Import Questions": "🚀 প্রক্রিয়া করে প্রশ্ন আমদানি করুন",
    "Importer needs extra packages: {0}. See requirements.txt.": "আমদানির জন্য অতিরিক্ত প্যাকেজ দরকার: {0}। requirements.txt দেখুন।",
    "Expected logic, test cases, rubric…": "প্রত্যাশিত যুক্তি, টেস্ট কেস, নির্দেশিকা…",
    "Please give the question a number / identifier.": "প্রশ্নটির একটি নম্বর / শনাক্তকারী দিন।",
    "That question number is already used.": "এই প্রশ্ন নম্বরটি আগেই ব্যবহার করা হয়েছে।",
    "OCR could not extract readable text.": "OCR পড়ার মতো লেখা বের করতে পারেনি।",
    "Import error: {0}": "আমদানিতে ত্রুটি: {0}",
    "Question number **{0}** is already used in this department.": "প্রশ্ন নম্বর **{0}** এই বিভাগে আগেই ব্যবহৃত হয়েছে।",
    "MCQ needs ≥2 options and the answer must exactly match one of them.": "বহুনির্বাচনী প্রশ্নে কমপক্ষে ২টি বিকল্প লাগবে এবং সঠিক উত্তর একটি বিকল্পের সঙ্গে হুবহু মিলতে হবে।",
    "MCQs require at least 2 options.": "বহুনির্বাচনী প্রশ্নে কমপক্ষে ২টি বিকল্প লাগবে।",
    "Model key / rubric: {0}": "আদর্শ উত্তর / নির্দেশিকা: {0}",
    "👨‍🏫 Evaluation & Marking Dashboard": "👨‍🏫 মূল্যায়ন ও নম্বর প্রদান ড্যাশবোর্ড",
    "{0} — review code and scripts, award marks, issue report cards": "{0} — কোড ও উত্তরপত্র দেখুন, নম্বর দিন, রিপোর্ট কার্ড প্রদান করুন",
    "Pending": "অপেক্ষমাণ",
    "In review": "মূল্যায়নাধীন",
    "Finalised": "চূড়ান্ত",
    "Show": "দেখান",
    "### {0} · Roll {1} · `{2}`": "### {0} · রোল {1} · `{2}`",
    "Submitted {0}": "জমা দেওয়ার সময়: {0}",
    "Marks": "নম্বর",
    "Percentage": "শতকরা",
    "Grade": "গ্রেড",
    "Result": "ফলাফল",
    "📥 Download {0}": "📥 {0} ডাউনলোড করুন",
    "**Typed answer**\n\n{0}": "**টাইপ করা উত্তর**\n\n{0}",
    "**Submitted code (never executed):**": "**জমা দেওয়া কোড (কখনো চালানো হয় না):**",
    "No answer provided.": "কোনো উত্তর দেওয়া হয়নি।",
    "No student submissions yet.": "এখনও কোনো শিক্ষার্থী উত্তর জমা দেয়নি।",
    "Nothing in this category.": "এই ধরনে কিছু নেই।",
    "Select submission": "জমা বেছে নিন",
    "**Overall feedback:** {0}": "**সামগ্রিক মন্তব্য:** {0}",
    "Finalised by {0} on {1}": "{0} কর্তৃক {1} তারিখে চূড়ান্ত করা হয়েছে",
    "🔓 Re-open for editing": "🔓 সম্পাদনার জন্য আবার খুলুন",
    "Overall feedback for the student": "শিক্ষার্থীর জন্য সামগ্রিক মন্তব্য",
    "💾 Save Progress": "💾 অগ্রগতি সংরক্ষণ করুন",
    "✅ Finalise & Generate Report Card": "✅ চূড়ান্ত করুন ও রিপোর্ট কার্ড তৈরি করুন",
    "⚠️ Danger zone": "⚠️ বিপজ্জনক অংশ",
    "I understand this permanently deletes the submission and its files": "আমি বুঝেছি এতে জমা ও তার ফাইলগুলো স্থায়ীভাবে মুছে যাবে",
    "🗑️ Delete submission": "🗑️ জমা মুছুন",
    "📄 Download Report Card (PDF)": "📄 রিপোর্ট কার্ড ডাউনলোড করুন (PDF)",
    "File is missing in storage.": "ফাইলটি সংরক্ষণস্থলে পাওয়া যাচ্ছে না।",
    "Student choice: **{0}** — Correct ✅": "শিক্ষার্থীর পছন্দ: **{0}** — সঠিক ✅",
    "Student choice: **{0}** — Incorrect ❌ · Key: **{1}**": "শিক্ষার্থীর পছন্দ: **{0}** — ভুল ❌ · সঠিক উত্তর: **{1}**",
    "Install reportlab to generate PDFs: pip install reportlab": "PDF তৈরির জন্য reportlab ইনস্টল করুন: pip install reportlab",
    "Auto-awarded: {0:.1f} / {1:.1f}": "স্বয়ংক্রিয় নম্বর: {0:.1f} / {1:.1f}",
    "**Awarded:** {0:.1f} / {1:.1f}  \n**Remark:** {2}": "**প্রাপ্ত নম্বর:** {0:.1f} / {1:.1f}  \n**মন্তব্য:** {2}",
    "Marks (max {0:.1f})": "নম্বর (সর্বোচ্চ {0:.1f})",
    "Faculty remark": "শিক্ষকের মন্তব্য",
    "e.g. Correct logic, missing edge-case handling": "যেমন: যুক্তি সঠিক, প্রান্তিক ক্ষেত্র বিবেচনা করা হয়নি",
    "🎓 Departmental Repository, Assessment & Grading Portal": "🎓 বিভাগীয় ভান্ডার, মূল্যায়ন ও গ্রেডিং পোর্টাল",
    "<div class='dept-card'><h3 style='margin:0'>🏛️ Select Your Department</h3><div style='margin-top:6px'>Pick the department whose assessments and resources you need.</div></div>": "<div class='dept-card'><h3 style='margin:0'>🏛️ আপনার বিভাগ নির্বাচন করুন</h3><div style='margin-top:6px'>যে বিভাগের মূল্যায়ন ও তথ্য প্রয়োজন সেটি বেছে নিন।</div></div>",
    "Choose the academic department whose resources you want to access": "যে শিক্ষা বিভাগের তথ্য দেখতে চান সেটি বেছে নিন",
    "🚀 Enter Student Portal": "🚀 শিক্ষার্থী পোর্টালে প্রবেশ করুন",
    "##### 🎓 Students\nTake assessments, review and edit answers, then download your report card.": "##### 🎓 শিক্ষার্থী\nমূল্যায়নে অংশ নিন, উত্তর দেখে সংশোধন করুন, তারপর রিপোর্ট কার্ড ডাউনলোড করুন।",
    "##### 👨‍🏫 Faculty\nSign in from the sidebar to create questions, evaluate and view analytics.": "##### 👨‍🏫 শিক্ষক\nপাশের মেনু থেকে লগইন করে প্রশ্ন তৈরি করুন, মূল্যায়ন করুন ও বিশ্লেষণ দেখুন।",
    "##### 🛡️ Administrators\nManage departmental faculty credentials and monitor all departments.": "##### 🛡️ অ্যাডমিনিস্ট্রেটর\nবিভাগীয় শিক্ষকদের লগইন তথ্য পরিচালনা করুন এবং সব বিভাগ পর্যবেক্ষণ করুন।",
    "Select a department…": "একটি বিভাগ বেছে নিন…",
    "🔐 Faculty and administrators: open **Faculty Login** from the sidebar. Teacher pages are never shown to students.": "🔐 শিক্ষক ও অ্যাডমিনিস্ট্রেটর: পাশের মেনু থেকে **শিক্ষক লগইন** খুলুন। শিক্ষকদের পাতা শিক্ষার্থীদের কখনো দেখানো হয় না।",
    "🔐 Faculty Sign-In": "🔐 শিক্ষক লগইন",
    "Department-scoped credentials issued by the administrator": "অ্যাডমিনিস্ট্রেটর প্রদত্ত বিভাগভিত্তিক লগইন তথ্য",
    "After 5 failed attempts the account is locked for 5 minutes. Sessions expire after 30 idle minutes.": "৫ বার ভুল করলে অ্যাকাউন্ট ৫ মিনিট বন্ধ থাকবে। ৩০ মিনিট নিষ্ক্রিয় থাকলে সেশন শেষ হয়ে যাবে।",
    "Signing in to: **{0}**": "লগইন করছেন: **{0}** বিভাগে",
    "Select your department on the **Home** page first (administrators may sign in directly).": "আগে **হোম** পাতায় আপনার বিভাগ বেছে নিন (অ্যাডমিনিস্ট্রেটর সরাসরি লগইন করতে পারেন)।",
    "Password": "পাসওয়ার্ড",
    "🔓 Sign In": "🔓 লগইন",
    "#### Q{0}. {1}": "#### প্রশ্ন {0}। {1}",
    "{0:.1f} mark(s) · {1}{2}": "{0:.1f} নম্বর · {1}{2}",
    "📝 Take Assessment": "📝 মূল্যায়নে অংশ নিন",
    "Department of {0} — answer, review, modify, then submit": "{0} বিভাগ — উত্তর দিন, দেখে নিন, প্রয়োজনে বদলান, তারপর জমা দিন",
    "Student Name": "শিক্ষার্থীর নাম",
    "Roll Number": "রোল নম্বর",
    "💡 Nothing is final yet. After answering you will get a **review screen** where you can still edit answers and replace uploaded files before the final submission.": "💡 এখনও কিছু চূড়ান্ত হয়নি। উত্তর দেওয়ার পর একটি **পর্যালোচনা পাতা** পাবেন, যেখানে চূড়ান্ত জমার আগে উত্তর বদলানো ও আপলোড করা ফাইল পাল্টানো যাবে।",
    "👀 Review My Answers →": "👀 আমার উত্তর দেখুন →",
    "🔍 Review Before Final Submission": "🔍 চূড়ান্ত জমার আগে পর্যালোচনা",
    "Check everything. You can still go back and change any answer.": "সবকিছু ভালো করে দেখুন। আপনি এখনও ফিরে গিয়ে যেকোনো উত্তর বদলাতে পারেন।",
    "**Name:** {0}  ·  **Roll No.:** {1}  ·  **Department:** {2}": "**নাম:** {0}  ·  **রোল নং:** {1}  ·  **বিভাগ:** {2}",
    "✅ I confirm these answers are my own work and I want to submit them.": "✅ আমি নিশ্চিত করছি এই উত্তরগুলো আমার নিজের এবং আমি এগুলো জমা দিতে চাই।",
    "✏️ Edit My Answers": "✏️ আমার উত্তর সংশোধন করব",
    "🚀 Final Submit": "🚀 চূড়ান্ত জমা দিন",
    "🎉 Assessment submitted successfully, {0}!": "🎉 {0}, আপনার মূল্যায়ন সফলভাবে জমা হয়েছে!",
    "### Submission ID: `{0}`": "### জমার আইডি: `{0}`",
    "<div class='pin-card'>YOUR PRIVATE ACCESS PIN<div class='pin'>{0}</div><div>Shown only once — you need <b>Submission ID + PIN</b> to download your report card.</div></div>": "<div class='pin-card'>আপনার ব্যক্তিগত অ্যাক্সেস পিন<div class='pin'>{0}</div><div>এটি শুধু একবারই দেখানো হয় — রিপোর্ট কার্ড ডাউনলোড করতে <b>জমার আইডি + পিন</b> লাগবে।</div></div>",
    "📥 Download Submission Receipt": "📥 জমার রসিদ ডাউনলোড করুন",
    "🔄 Start a New Assessment": "🔄 নতুন মূল্যায়ন শুরু করুন",
    "🎓 My Report Card": "🎓 আমার রিপোর্ট কার্ড",
    "Enter the Submission ID and PIN you received after submitting": "জমা দেওয়ার পর পাওয়া জমার আইডি ও পিন লিখুন",
    "📎 Attached: **{0}** ({1:.1f} KB) — upload below to replace": "📎 সংযুক্ত: **{0}** ({1:.1f} KB) — বদলাতে নিচে নতুন ফাইল আপলোড করুন",
    "Remove": "সরান",
    "e.g. Rahul Sharma": "যেমন: রাহুল শর্মা",
    "e.g. 102": "যেমন: 102",
    "<br>": "<br>",
    "📎 **{0}:** `{1}` ({2:.1f} KB)": "📎 **{0}:** `{1}` ({2:.1f} KB)",
    "A submission already exists for this roll number. Please contact your faculty if this is a mistake.": "এই রোল নম্বরে আগেই একটি জমা আছে। ভুল হয়ে থাকলে শিক্ষকের সঙ্গে যোগাযোগ করুন।",
    "MCQ marks (auto-graded)": "বহুনির্বাচনী নম্বর (স্বয়ংক্রিয়)",
    "Other answers": "অন্যান্য উত্তর",
    "Department of {0}": "{0} বিভাগ",
    "No questions have been published for this department yet. Please check back later.": "এই বিভাগের জন্য এখনও কোনো প্রশ্ন প্রকাশিত হয়নি। পরে আবার দেখুন।",
    "Access PIN": "অ্যাক্সেস পিন",
    "🔎 Find My Report Card": "🔎 আমার রিপোর্ট কার্ড খুঁজুন",
    "Choose": "বেছে নিন",
    "Please enter both your name and roll number.": "আপনার নাম ও রোল নম্বর দুটিই লিখুন।",
    "⚠️ Not answered": "⚠️ উত্তর দেওয়া হয়নি",
    "Too many wrong PINs. Try again in {0} minute(s).": "অনেকবার ভুল পিন দেওয়া হয়েছে। {0} মিনিট পরে আবার চেষ্টা করুন।",
    "⏳ Your answers are received, but the faculty has not finalised the evaluation yet.": "⏳ আপনার উত্তর পাওয়া গেছে, কিন্তু শিক্ষক এখনও মূল্যায়ন চূড়ান্ত করেননি।",
    "Report card ready for **{0}** (Roll {1})": "**{0}** (রোল {1}) এর রিপোর্ট কার্ড প্রস্তুত",
    "Answer": "উত্তর",
    "Selected: **{0}**": "নির্বাচিত: **{0}**",
    "Submission ID or PIN is incorrect.": "জমার আইডি বা পিন সঠিক নয়।",
    "📄 Download Official Report Card (PDF)": "📄 অফিসিয়াল রিপোর্ট কার্ড ডাউনলোড করুন (PDF)",
    "Type a concise answer…": "সংক্ষিপ্ত উত্তর লিখুন…",
    "Code": "কোড",
    "PDF support (reportlab) is not installed on the server.": "সার্ভারে PDF সুবিধা (reportlab) ইনস্টল করা নেই।",
    "Write the detailed answer / derivation…": "বিস্তারিত উত্তর / প্রমাণ লিখুন…",
    "# Paste or type your Python code here (it is stored, never executed)": "# আপনার Python কোড এখানে পেস্ট বা টাইপ করুন (এটি শুধু সংরক্ষিত হয়, কখনো চালানো হয় না)",
    "Submission ID": "জমার আইডি",
    "e.g. {0}-0001": "যেমন: {0}-0001",
    "## 🎓 Portal": "## 🎓 পোর্টাল",
    "**Department:** {0}": "**বিভাগ:** {0}",
    "Navigate": "পাতা বেছে নিন",
    "⛔ Access denied. This page is restricted to faculty of the selected department.": "⛔ প্রবেশ নিষেধ। এই পাতা শুধু নির্বাচিত বিভাগের শিক্ষকদের জন্য।",
    "⛔ Access denied. Administrators only.": "⛔ প্রবেশ নিষেধ। শুধুমাত্র অ্যাডমিনিস্ট্রেটরদের জন্য।",
    "<span class='role-chip student'>STUDENT / GUEST</span>": "<span class='role-chip student'>শিক্ষার্থী / অতিথি</span>",
    "<span class='role-chip'>{0} · {1}</span>": "<span class='role-chip'>{0} · {1}</span>",
    "Session auto-expires after 30 idle minutes.": "৩০ মিনিট নিষ্ক্রিয় থাকলে সেশন নিজে থেকে শেষ হবে।",
    "💾 Storage problem: {0}": "💾 সংরক্ষণে সমস্যা: {0}",
    "Check the Supabase keys in Secrets and the setup SQL (Admin Console → Storage & Backup → Test connection).": "Secrets-এ Supabase কী এবং সেটআপ SQL ঠিক আছে কিনা দেখুন (অ্যাডমিন কনসোল → সংরক্ষণ ও ব্যাকআপ → সংযোগ পরীক্ষা)।",
    "Please select a department on the Home page first.": "আগে হোম পাতায় একটি বিভাগ বেছে নিন।",
    "🏠 Home": "🏠 হোম",
    "🔐 Faculty Login": "🔐 শিক্ষক লগইন",
    "✍️ Question Creator": "✍️ প্রশ্ন তৈরি",
    "👨‍🏫 Evaluation": "👨‍🏫 মূল্যায়ন",
    "📊 Analytics": "📊 বিশ্লেষণ",
    "🛡️ Admin Console": "🛡️ অ্যাডমিন কনসোল",
    "⚙️ Account": "⚙️ অ্যাকাউন্ট",
    "admin": "অ্যাডমিন",
    "teacher": "শিক্ষক",
    "ADMIN": "অ্যাডমিন",
    "TEACHER": "শিক্ষক",
    "All": "সব",
    "PENDING ⏳": "অপেক্ষমাণ ⏳",
    "IN REVIEW ✏️": "মূল্যায়নাধীন ✏️",
    "FINALISED ✅": "চূড়ান্ত ✅",
    "Multiple Choice (MCQ)": "বহুনির্বাচনী (MCQ)",
    "Short Answer": "সংক্ষিপ্ত উত্তর",
    "Long Answer / Descriptive": "দীর্ঘ উত্তর / বর্ণনামূলক",
    "Programming / Code": "প্রোগ্রামিং / কোড",
    "PASS ✅": "পাস ✅",
    "FAIL ❌": "ফেল ❌",
    "PASS": "পাস",
    "FAIL": "ফেল",
    "Awaiting faculty evaluation ⏳": "শিক্ষকের মূল্যায়নের অপেক্ষায় ⏳",
    "Code file": "কোড ফাইল",
    "Document / image": "নথি / ছবি",
    "📄 Upload handwritten answer (PDF / PNG / JPG) — optional": "📄 হাতে লেখা উত্তর আপলোড করুন (PDF / PNG / JPG) — ঐচ্ছিক",
    "📄 Upload handwritten answer script (PDF / PNG / JPG) — optional": "📄 হাতে লেখা উত্তরপত্র আপলোড করুন (PDF / PNG / JPG) — ঐচ্ছিক",
    "🐍 Upload code file (.py / .txt editor output)": "🐍 কোড ফাইল আপলোড করুন (.py / .txt)",
    "🖼️ Upload output screenshot / report (PDF / PNG / JPG) — optional": "🖼️ আউটপুটের স্ক্রিনশট / প্রতিবেদন আপলোড করুন (PDF / PNG / JPG) — ঐচ্ছিক",
    "— not selected —": "— নির্বাচিত হয়নি —",
    "MOVE YOUR MOUSE · EXPLORE THE BRIDGE": "মাউস নাড়ান · ঘুরে দেখুন",
    "Prabhu Jagatbandhu College": "প্রভু জগদ্বন্ধু কলেজ",
    "Language / ভাষা": "ভাষা / Language",
    "Use the menu on the left (☰ on phones) to switch language.": "ভাষা বদলাতে বাঁ পাশের মেনু (ফোনে ☰) ব্যবহার করুন।",
    "No.": "নং",
    "Identifier": "শনাক্তকারী",
    "Type": "ধরন",
    "Roll": "রোল",
    "Student": "শিক্ষার্থী",
    "Percent": "শতকরা (%)",
    "Max": "পূর্ণমান",
    "Date": "তারিখ",
    "Submission": "জমা",
    "Progress %": "অগ্রগতি %",
    "Avg %": "গড় %",
    "Pass rate %": "পাসের হার %",
    "Marks Awarded": "প্রাপ্ত নম্বর",
    "Enter both username and password.": "ইউজারনেম ও পাসওয়ার্ড দুটিই লিখুন।",
    "Select your department on the Home page first.": "আগে হোম পাতায় আপনার বিভাগ বেছে নিন।",
    "Invalid username or password.": "ইউজারনেম বা পাসওয়ার্ড ভুল।",
    "Password must contain both letters and digits.": "পাসওয়ার্ডে অক্ষর ও সংখ্যা দুটিই থাকতে হবে।",
    "Choose a different username.": "অন্য একটি ইউজারনেম বেছে নিন।",
    "That username already exists in this department.": "এই বিভাগে ইউজারনেমটি আগেই আছে।",
    "Account not found.": "অ্যাকাউন্ট পাওয়া যায়নি।",
    "Current password is incorrect.": "বর্তমান পাসওয়ার্ড ভুল।",
    "New password must differ from the current one.": "নতুন পাসওয়ার্ড বর্তমানটির থেকে আলাদা হতে হবে।",
    "⏱️ Your session expired. Please sign in again.": "⏱️ আপনার সেশন শেষ হয়ে গেছে। আবার লগইন করুন।",
    "🔑 Please set a new password to continue.": "🔑 চালিয়ে যেতে একটি নতুন পাসওয়ার্ড দিন।",
    "✅ Password updated. Use the NEW password the next time you sign in.": "✅ পাসওয়ার্ড বদলানো হয়েছে। পরেরবার লগইনে নতুন পাসওয়ার্ড ব্যবহার করুন।",
    "Finalised, but PDF support (reportlab) is not installed — run: pip install reportlab": "চূড়ান্ত হয়েছে, কিন্তু PDF সুবিধা (reportlab) ইনস্টল করা নেই — চালান: pip install reportlab",
}

BN_PATTERNS = [
    (re.compile(r"Password must be at least (\\d+) characters\\."), "পাসওয়ার্ড কমপক্ষে \\1টি অক্ষরের হতে হবে।"),
    (re.compile(r"Too many failed attempts\\. Try again in (\\d+) minute\\(s\\)\\."), "অনেকবার ভুল হয়েছে। \\1 মিনিট পরে আবার চেষ্টা করুন।"),
    (re.compile(r"Q(.+): '(.+)' is larger than (\\d+) MB and was ignored\\."), "প্রশ্ন \\1: '\\2' ফাইলটি \\3 MB-এর চেয়ে বড়, তাই বাদ দেওয়া হয়েছে।"),
    (re.compile(r"Saved Question (.+) \\((.+) marks\\)\\."), "প্রশ্ন \\1 সংরক্ষিত হয়েছে (\\2 নম্বর)।"),
    (re.compile(r"Updated Question (.+)\\."), "প্রশ্ন \\1 হালনাগাদ হয়েছে।"),
    (re.compile(r"Deleted Question (.+)\\."), "প্রশ্ন \\1 মুছে ফেলা হয়েছে।"),
    (re.compile(r"Imported (\\d+) questions \\((.+) marks each\\) — review their numbers and marks below\\."), "\\1টি প্রশ্ন আমদানি হয়েছে (প্রতিটি \\2 নম্বর) — নিচে তাদের নম্বর-ক্রম ও মান দেখে নিন।"),
    (re.compile(r"✅ Finalised (.+) — report card generated\\."), "✅ \\1 চূড়ান্ত হয়েছে — রিপোর্ট কার্ড তৈরি হয়েছে।"),
    (re.compile(r"Progress saved for (.+)\\."), "\\1-এর অগ্রগতি সংরক্ষিত হয়েছে।"),
]

DEPT_BN = {
    "Bengali": "বাংলা",
    "English": "ইংরেজি",
    "Philosophy": "দর্শন",
    "Political Science": "রাষ্ট্রবিজ্ঞান",
    "History": "ইতিহাস",
    "Geography": "ভূগোল",
    "Sanskrit": "সংস্কৃত",
    "Economics": "অর্থনীতি",
    "Sociology": "সমাজবিজ্ঞান",
    "Education": "শিক্ষাবিজ্ঞান",
    "Physics": "পদার্থবিদ্যা",
    "Chemistry": "রসায়নবিদ্যা",
    "Mathematics": "গণিত",
    "Electronics": "ইলেকট্রনিক্স",
    "Computer Science": "কম্পিউটার বিজ্ঞান",
    "Botany": "উদ্ভিদবিদ্যা",
    "Zoology": "প্রাণিবিদ্যা",
    "Food & Nutrition": "খাদ্য ও পুষ্টিবিজ্ঞান",
    "Commerce": "বাণিজ্য",
    "Library Science": "গ্রন্থাগার বিজ্ঞান",
    "CVAC": "CVAC", "IDC": "IDC", "AECC": "AECC",
}


# ======================================================================
# I18N — English / Bengali interface text.
# ======================================================================
LANGS = {"en": "English", "bn": "বাংলা"}


def lang():
    return st.session_state.get("lang", DEFAULT_LANGUAGE)


def tr(text):
    """Translate a plain string (exact match first, then regex patterns). Unknown text stays English."""
    if lang() != "bn" or not isinstance(text, str):
        return text
    if text in BN:
        return BN[text]
    for rx, out in BN_PATTERNS:
        m = rx.match(text)
        if m:
            return m.expand(out)
    return text


def _loc(arg):
    """Arguments that are department names / known labels are shown in the active language too."""
    if lang() == "bn" and isinstance(arg, str):
        return DEPT_BN.get(arg) or BN.get(arg, arg)
    return arg


def trf(template, *args):
    """Translate a template containing {0}, {1}... placeholders, then fill in the values."""
    tpl = BN.get(template, template) if lang() == "bn" else template
    args = tuple(_loc(a) for a in args)
    try:
        return tpl.format(*args)
    except (IndexError, KeyError, ValueError):
        return template.format(*args)


def dname(dept):
    """Department name for display."""
    return DEPT_BN.get(dept, dept) if lang() == "bn" and dept else dept


# ======================================================================
# GRADING — Question normalisation and mark / grade calculations (pure functions, no Streamlit).
# ======================================================================
def natural_key(value):
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", str(value))]


def normalize_question(q):
    q = dict(q)
    q.setdefault("type", "mcq")
    q["number"] = str(q.get("number") or q.get("id"))
    q["identifier"] = str(q.get("identifier") or "")
    q["max_marks"] = float(q.get("max_marks") or DEFAULT_MARKS.get(q["type"], 1.0))
    q.setdefault("options", [])
    q["image"] = q.get("image") or ""
    q.setdefault("answer", "")
    return q


def grade_for(percent):
    for lo, grade, desc in GRADE_SCALE:
        if percent >= lo:
            return grade, desc
    return "F", "Fail"


def totals(sub):
    paper = sub.get("paper", [])
    marks = sub.get("marks", {})
    max_total = sum(float(q["max_marks"]) for q in paper)
    got = 0.0
    for q in paper:
        got += min(float(marks.get(str(q["id"]), 0) or 0), float(q["max_marks"]))
    got = max(0.0, got)
    pct = got / max_total * 100 if max_total else 0.0
    grade, desc = grade_for(pct)
    return {
        "obtained": round(got, 2), "max": round(max_total, 2), "percent": round(pct, 2),
        "grade": grade, "grade_desc": desc, "passed": pct >= PASS_PERCENT,
    }


def norm_roll(roll):
    """Roll numbers are compared ignoring spaces and case."""
    return re.sub(r"\s+", "", str(roll)).upper()


# ======================================================================
# STORAGE — Persistence layer.
# ======================================================================
class StorageError(Exception):
    """Raised when the storage backend cannot be reached or rejects a request."""


@st.cache_resource
def _get_lock():
    # one lock shared by all sessions, surviving Streamlit script reruns
    return threading.RLock()


_LOCK = _get_lock()


def locked(fn):
    """Serialise read-modify-write helpers so concurrent sessions cannot overwrite each other."""
    @wraps(fn)
    def wrapper(*a, **kw):
        with _LOCK:
            return fn(*a, **kw)
    return wrapper


def slugify(name):
    return re.sub(r"[^a-z0-9]+", "-", str(name).lower()).strip("-")


def now():
    """Current time in the college time zone, as a naive datetime (all stored timestamps use this zone)."""
    return datetime.now(ZoneInfo(TIMEZONE)).replace(tzinfo=None)


def now_str():
    return now().strftime("%Y-%m-%d %H:%M:%S")


def parse_dt(text):
    """'2026-11-14 10:30[:00]' -> datetime (None for empty / invalid)."""
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.strptime(str(text), fmt)
        except ValueError:
            continue
    return None


SETUP_SQL = """create table if not exists public.documents (
  path text primary key,
  data jsonb not null,
  updated_at timestamptz not null default now()
);
create index if not exists documents_path_prefix on public.documents (path text_pattern_ops);
alter table public.documents enable row level security;
-- No policies on purpose: only the secret service_role key (kept in Streamlit Secrets) can read/write."""


def test_status(t, at):
    """'scheduled' (not open yet) / 'open' / 'closed' for a published test at time `at`."""
    o, c = parse_dt(t.get("open_at")), parse_dt(t.get("close_at"))
    if o and at < o:
        return "scheduled"
    if c and at > c:
        return "closed"
    return "open"


def attempt_deadline(t, started):
    """When an attempt that began at `started` must end: start + duration, but never after the closing time."""
    cands = []
    if t.get("duration_min"):
        cands.append(started + timedelta(minutes=int(t["duration_min"])))
    c = parse_dt(t.get("close_at"))
    if c:
        cands.append(c)
    return min(cands) if cands else None


# ====================================================================== local disk backend
class LocalBackend:
    name = "Local disk"
    persistent = False

    def __init__(self, root):
        self.root = Path(root)

    def _doc(self, key):
        p = (self.root / f"{key}.json").resolve()
        p.relative_to(self.root.resolve())          # refuse path escapes
        return p

    def get(self, key, default=None):
        p = self._doc(key)
        if not p.exists() or p.stat().st_size == 0:
            return default
        try:
            return json.loads(p.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            return default

    def put(self, key, data):
        p = self._doc(key)
        p.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=p.parent, suffix=".tmp")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2, ensure_ascii=False)
            os.replace(tmp, p)
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)

    def delete(self, key):
        p = self._doc(key)
        if p.exists():
            p.unlink()

    def keys(self, prefix):
        d = self.root / prefix.rstrip("/")
        if not d.is_dir():
            return []
        return sorted(f"{prefix.rstrip('/')}/{f.stem}" for f in d.glob("*.json"))

    def docs(self, prefix):
        return [(k, self.get(k)) for k in self.keys(prefix)]

    def all_docs(self):
        out = {}
        for f in self.root.rglob("*.json"):
            if "files" in f.relative_to(self.root).parts[:1]:
                continue
            out[str(f.relative_to(self.root).with_suffix("")).replace(os.sep, "/")] = json.loads(f.read_text(encoding="utf-8"))
        return out

    def all_keys(self):
        out = []
        for f in self.root.rglob("*.json"):
            rel = f.relative_to(self.root)
            if rel.parts[0] != "files":
                out.append(str(rel.with_suffix("")).replace(os.sep, "/"))
        return out

    # binary files
    def _file(self, key):
        p = (self.root / "files" / key).resolve()
        p.relative_to((self.root / "files").resolve())
        return p

    def put_file(self, key, data, content_type=None):
        p = self._file(key)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)

    def get_file(self, key):
        p = self._file(key)
        return p.read_bytes() if p.exists() else None

    def delete_file(self, key):
        p = self._file(key)
        if p.exists():
            p.unlink()

    def signed_url(self, key, seconds=600):
        return None                                     # local disk: no direct links

    # audit log
    def log(self, line):
        p = self.root / "auth" / "audit.log"
        p.parent.mkdir(parents=True, exist_ok=True)
        with open(p, "a", encoding="utf-8") as f:
            f.write(line + "\n")

    def read_log(self, limit):
        p = self.root / "auth" / "audit.log"
        return p.read_text(encoding="utf-8").splitlines()[-limit:][::-1] if p.exists() else []

    def check(self):
        return True, f"Using local disk at {self.root}. On Streamlit Cloud this is erased on every restart."


# ====================================================================== Supabase backend
class SupabaseBackend:
    name = "Supabase"
    persistent = True
    TABLE = "documents"
    BUCKET = "portal-files"
    PAGE = 1000

    def __init__(self, url, key):
        self.url = url.rstrip("/")
        self.s = requests.Session()
        self.s.headers.update({"apikey": key})
        if not key.startswith("sb_"):          # legacy JWT keys also go in the Authorization header
            self.s.headers["Authorization"] = f"Bearer {key}"

    def _req(self, method, path, ok=(), **kw):
        try:
            r = self.s.request(method, self.url + path, timeout=25, **kw)
        except requests.RequestException as e:
            raise StorageError(f"Cannot reach Supabase: {e}") from e
        if r.status_code >= 400 and r.status_code not in ok:
            raise StorageError(f"Supabase error {r.status_code}: {r.text[:300]}")
        return r

    # ---- documents
    def get(self, key, default=None):
        rows = self._req("GET", f"/rest/v1/{self.TABLE}", params={"path": f"eq.{key}", "select": "data"}).json()
        return rows[0]["data"] if rows else default

    def put(self, key, data):
        body = json.dumps({"path": key, "data": data, "updated_at": datetime.now(timezone.utc).isoformat()})
        self._req("POST", f"/rest/v1/{self.TABLE}", params={"on_conflict": "path"},
                  headers={"Prefer": "resolution=merge-duplicates,return=minimal",
                           "Content-Type": "application/json"}, data=body.encode("utf-8"))

    def delete(self, key):
        self._req("DELETE", f"/rest/v1/{self.TABLE}", params={"path": f"eq.{key}"})

    def _page(self, params):
        out, offset = [], 0
        while True:
            rows = self._req("GET", f"/rest/v1/{self.TABLE}",
                             params={**params, "order": "path.asc", "limit": str(self.PAGE), "offset": str(offset)}).json()
            out += rows
            if len(rows) < self.PAGE:
                return out
            offset += self.PAGE

    def keys(self, prefix):
        return [r["path"] for r in self._page({"path": f"like.{prefix}*", "select": "path"})]

    def docs(self, prefix):
        return [(r["path"], r["data"]) for r in self._page({"path": f"like.{prefix}*", "select": "path,data"})]

    def all_docs(self):
        return {r["path"]: r["data"] for r in self._page({"select": "path,data"})}

    def all_keys(self):
        return [r["path"] for r in self._page({"select": "path"})]

    # ---- files (private bucket)
    def _obj(self, key):
        return f"/storage/v1/object/{self.BUCKET}/{quote(key, safe='/')}"

    def put_file(self, key, data, content_type=None):
        self._req("POST", self._obj(key), data=data,
                  headers={"x-upsert": "true", "Content-Type": content_type or "application/octet-stream"})

    def get_file(self, key):
        r = self._req("GET", f"/storage/v1/object/authenticated/{self.BUCKET}/{quote(key, safe='/')}", ok=(400, 404))
        if r.status_code == 200:
            return r.content
        if "not found" in r.text.lower() or "not_found" in r.text.lower() or r.status_code == 404:
            return None
        raise StorageError(f"Supabase storage error {r.status_code}: {r.text[:200]}")

    def delete_file(self, key):
        self._req("DELETE", self._obj(key), ok=(400, 404))

    def signed_url(self, key, seconds=600):
        """Temporary direct link to a private file (opens in the browser's own viewer)."""
        r = self._req("POST", f"/storage/v1/object/sign/{self.BUCKET}/{quote(key, safe='/')}", json={"expiresIn": seconds}, ok=(400, 404))
        if r.status_code != 200:
            return None
        path = r.json().get("signedURL") or r.json().get("signedUrl") or ""
        return f"{self.url}/storage/v1{path}" if path.startswith("/") else (path or None)

    # ---- audit log (one tiny row per event, ordered by key)
    def log(self, line):
        key = f"audit/{datetime.now(timezone.utc):%Y%m%d%H%M%S%f}-{secrets.token_hex(2)}"
        self.put(key, {"line": line})

    def read_log(self, limit):
        rows = self._req("GET", f"/rest/v1/{self.TABLE}", params={
            "path": "like.audit/*", "select": "data", "order": "path.desc", "limit": str(limit)}).json()
        return [r["data"]["line"] for r in rows]

    def check(self):
        try:
            self._req("GET", f"/rest/v1/{self.TABLE}", params={"select": "path", "limit": "1"})
        except StorageError as e:
            return False, (f"Table '{self.TABLE}' is not reachable: {e}\n\n"
                           "Check SUPABASE_URL / SUPABASE_SERVICE_KEY and that you ran the setup SQL.")
        try:
            r = self._req("GET", f"/storage/v1/bucket/{self.BUCKET}", ok=(400, 404))
            if r.status_code != 200:
                self._req("POST", "/storage/v1/bucket", ok=(409,),
                          json={"id": self.BUCKET, "name": self.BUCKET, "public": False})
        except StorageError as e:
            return False, f"Database OK, but the file bucket '{self.BUCKET}' could not be used: {e}"
        return True, "Connected: database table and private file bucket are ready."


def _secret(name):
    try:
        v = st.secrets.get(name)
    except Exception:  # no secrets file configured
        v = None
    return v or os.environ.get(name)


@st.cache_resource
def _make_backend():
    url, key = _secret("SUPABASE_URL"), _secret("SUPABASE_SERVICE_KEY")
    return SupabaseBackend(str(url), str(key)) if url and key else LocalBackend(DATA_DIR)


def backend():
    return _make_backend()


def doc_get(key, default=None):
    return backend().get(key, default)


def doc_put(key, data):
    backend().put(key, data)


# ====================================================================== department store
class DeptStore:
    """Questions, submissions, uploads and report cards of ONE department."""

    def __init__(self, dept):
        self.dept = dept
        self.slug = slugify(dept)
        self.b = backend()
        self._qkey = f"departments/{self.slug}/questions"
        self._sprefix = f"departments/{self.slug}/submissions/"
        self._fprefix = f"departments/{self.slug}/"
        self._mprefix = f"departments/{self.slug}/materials/"
        self._tprefix = f"departments/{self.slug}/tests/"
        self._aprefix = f"departments/{self.slug}/attempts/"
        self._rkey = f"departments/{self.slug}/roster"

    # ---------------- questions ----------------
    def raw_questions(self):
        raw = self.b.get(self._qkey, None)
        if raw is None:
            raw = []
            legacy = BASE_DIR / "question.json"      # one-time import of the old Physics bank
            if self.slug == "physics" and legacy.exists():
                try:
                    raw = json.loads(legacy.read_text(encoding="utf-8"))
                    self.b.put(self._qkey, raw)
                except (OSError, json.JSONDecodeError):
                    raw = []
        return raw

    def questions(self):
        qs = [normalize_question(q) for q in self.raw_questions()]
        return sorted(qs, key=lambda q: natural_key(q["number"]))

    def save_questions(self, questions):
        self.b.put(self._qkey, questions)

    def number_exists(self, number, exclude_id=None):
        return any(
            q["number"].strip().lower() == str(number).strip().lower() and q["id"] != exclude_id
            for q in self.questions()
        )

    def free_number(self, preferred=None):
        taken = {q["number"].strip().lower() for q in self.questions()}
        if preferred and str(preferred).lower() not in taken:
            return str(preferred)
        n = 1
        while str(n) in taken:
            n += 1
        return str(n)

    def add_question(self, q):
        with _LOCK:
            qs = self.raw_questions()
            q = dict(q)
            q["id"] = max([x.get("id", 0) for x in qs], default=0) + 1
            qs.append(q)
            self.save_questions(qs)
            return q["id"]

    # ---------------- submissions (one document each) ----------------
    def submissions(self):
        subs = [d for _, d in self.b.docs(self._sprefix)]
        return sorted(subs, key=lambda s: natural_key(s["submission_id"]))

    def get_submission(self, sub_id):
        return self.b.get(self._sprefix + sub_id, None)

    def add_submission(self, sub):
        with _LOCK:
            seq = max([int(k.rsplit("-", 1)[-1]) for k in self.b.keys(self._sprefix)], default=0) + 1
            sid = f"{self.slug[:3].upper()}-{seq:04d}"
            sub = dict(sub)
            sub["submission_id"] = sid
            self.b.put(self._sprefix + sid, sub)
            return sid

    def update_submission(self, sub_id, updates):
        with _LOCK:
            sub = self.get_submission(sub_id)
            if sub is None:
                return None
            sub.update(updates)
            self.b.put(self._sprefix + sub_id, sub)
            return sub

    def delete_submission(self, sub_id):
        with _LOCK:
            sub = self.get_submission(sub_id)
            if sub is None:
                return
            for ans in sub.get("answers", {}).values():
                for f in ans.get("files", {}).values():
                    if self._safe_rel(f.get("path", "")):
                        self.b.delete_file(self._fprefix + f["path"])
            self.b.delete_file(f"{self._fprefix}reports/{sub_id}.pdf")
            if sub.get("test_id"):                      # clear the attempt too, so the student can take the test again
                self.b.delete(self._akey(sub["test_id"], sub["roll_no"]))
            self.b.delete(self._sprefix + sub_id)

    # ---------------- uploads & report cards ----------------
    @staticmethod
    def _safe_rel(rel):
        return bool(rel) and rel.startswith("uploads/") and ".." not in rel and "\\" not in rel

    def save_upload(self, sub_id, qid, slot, filename, data):
        safe = re.sub(r"[^A-Za-z0-9._-]", "_", Path(filename).name)[-80:]
        rel = f"uploads/{sub_id}_Q{qid}_{slot}_{secrets.token_hex(3)}_{safe}"
        ctype = mimetypes.guess_type(safe)[0] or "application/octet-stream"
        self.b.put_file(self._fprefix + rel, data, ctype)
        return rel

    def read_upload(self, rel):
        """Bytes of a stored upload, or None (also None for any path outside this department's uploads)."""
        return self.b.get_file(self._fprefix + rel) if self._safe_rel(rel) else None

    def save_report(self, sub_id, pdf_bytes):
        self.b.put_file(f"{self._fprefix}reports/{sub_id}.pdf", pdf_bytes, "application/pdf")

    def load_report(self, sub_id):
        return self.b.get_file(f"{self._fprefix}reports/{sub_id}.pdf")

    # ---------------- question pictures (formulas / diagrams kept exactly as drawn) ----------------
    def save_qimage(self, png_bytes):
        rel = f"qimages/Q_{secrets.token_hex(6)}.png"
        self.b.put_file(self._fprefix + rel, png_bytes, "image/png")
        return rel

    def read_qimage(self, rel):
        ok = bool(rel) and rel.startswith("qimages/") and ".." not in rel and "\\" not in rel
        return self.b.get_file(self._fprefix + rel) if ok else None

    # ---------------- study materials: documents + files, one folder tree per department ----------------
    def materials(self):
        items = [d for _, d in self.b.docs(self._mprefix)]
        return sorted(items, key=lambda m: m["uploaded_at"], reverse=True)

    def get_material(self, mid):
        return self.b.get(self._mprefix + mid, None)

    def add_material(self, meta, filename, data):
        """Save one file under departments/<dept>/materials/<category>/ and register it. Returns its id."""
        with _LOCK:
            seq = max([int(k.rsplit("-", 1)[-1]) for k in self.b.keys(self._mprefix)], default=0) + 1
            mid = f"MAT-{seq:04d}"
            safe = re.sub(r"[^A-Za-z0-9._-]", "_", Path(filename).name)[-90:]
            rel = f"materials/{meta['category']}/{mid}_{safe}"
            self.b.put_file(self._fprefix + rel, data, mimetypes.guess_type(safe)[0] or "application/octet-stream")
            doc = {**meta, "id": mid, "filename": Path(filename).name, "path": rel,
                   "size": len(data), "uploaded_at": now_str()}
            self.b.put(self._mprefix + mid, doc)
            return mid

    def update_material(self, mid, updates):
        with _LOCK:
            m = self.get_material(mid)
            if m is None:
                return None
            m.update({k: v for k, v in updates.items() if k in ("title", "subject", "semester", "description")})
            self.b.put(self._mprefix + mid, m)
            return m

    def delete_material(self, mid):
        with _LOCK:
            m = self.get_material(mid)
            if m is None:
                return
            if m.get("path", "").startswith("materials/") and ".." not in m["path"]:
                self.b.delete_file(self._fprefix + m["path"])
            self.b.delete(self._mprefix + mid)

    def material_link(self, mid):
        """Temporary direct link to the file (Supabase only), or None."""
        m = self.get_material(mid)
        if not m or not m.get("path", "").startswith("materials/") or ".." in m["path"]:
            return None
        try:
            return self.b.signed_url(self._fprefix + m["path"], 600)
        except StorageError:
            return None

    def read_material(self, mid):
        """File bytes of a material (None if missing or the stored path is unsafe)."""
        m = self.get_material(mid)
        if not m or not m.get("path", "").startswith("materials/") or ".." in m["path"]:
            return None
        return self.b.get_file(self._fprefix + m["path"])


    # ---------------- tests (named assessments with a window, timer and question selection) ----------------
    def tests(self):
        return sorted([d for _, d in self.b.docs(self._tprefix)], key=lambda t: t["created_at"], reverse=True)

    def get_test(self, tid):
        return self.b.get(self._tprefix + tid, None)

    def add_test(self, meta):
        with _LOCK:
            seq = max([int(k.rsplit("-", 1)[-1]) for k in self.b.keys(self._tprefix)], default=0) + 1
            tid = f"T-{seq:04d}"
            self.b.put(self._tprefix + tid, {**meta, "id": tid, "created_at": now_str()})
            return tid

    def update_test(self, tid, meta):
        with _LOCK:
            t = self.get_test(tid)
            if t is None:
                return None
            t.update(meta)
            self.b.put(self._tprefix + tid, t)
            return t

    def delete_test(self, tid):
        self.b.delete(self._tprefix + tid)

    # ---------------- class roster (students who may log in with roll number + PIN) ----------------
    norm_roll = staticmethod(norm_roll)

    def roster(self):
        return self.b.get(self._rkey, {}) or {}

    def has_roster(self):
        return bool(self.roster())

    def import_students(self, rows, reset_existing=False):
        """rows: [{roll, name, semester}]. New students get a random 6-digit PIN (returned ONCE, stored hashed)."""
        with _LOCK:
            r, creds, updated = self.roster(), [], 0
            for row in rows:
                key, name = norm_roll(row["roll"]), row["name"].strip()
                if not key or not name:
                    continue
                if key in r and not reset_existing:
                    r[key].update(name=name, semester=row.get("semester", ""))
                    updated += 1
                    continue
                pin = f"{secrets.randbelow(10 ** 6):06d}"
                r[key] = {"roll": row["roll"].strip(), "name": name, "semester": row.get("semester", ""),
                          "pin": _pin_hash(pin), "created": now_str()}
                creds.append({"roll": r[key]["roll"], "name": name, "pin": pin})
            self.b.put(self._rkey, r)
            return creds, updated

    def reset_student_pin(self, key):
        with _LOCK:
            r = self.roster()
            if key not in r:
                return None
            pin = f"{secrets.randbelow(10 ** 6):06d}"
            r[key]["pin"] = _pin_hash(pin)
            self.b.put(self._rkey, r)
            return pin

    def delete_student(self, key):
        with _LOCK:
            r = self.roster()
            r.pop(key, None)
            self.b.put(self._rkey, r)

    def clear_roster(self):
        self.b.delete(self._rkey)

    # ---------------- attempts (start time of a timed test, so a refresh cannot restart the clock) ----------------
    def _akey(self, tid, roll):
        return f"{self._aprefix}{tid}__{slugify(roll)}"

    def get_attempt(self, tid, roll):
        return self.b.get(self._akey(tid, roll), None)

    def start_attempt(self, tid, roll):
        with _LOCK:
            a = self.get_attempt(tid, roll)
            if a is None:
                a = {"test_id": tid, "roll": roll, "started_at": now_str()}
                self.b.put(self._akey(tid, roll), a)
            return a

    def submission_for(self, tid, roll):
        n = norm_roll(roll)
        return next((s for s in self.submissions() if s.get("test_id") == tid and norm_roll(s["roll_no"]) == n), None)


def _pin_hash(pin):
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", pin.encode(), salt, PIN_ITERATIONS)
    return {"salt": salt.hex(), "hash": digest.hex(), "iterations": PIN_ITERATIONS}


# ====================================================================== automatic backups
BACKUP_PREFIX = "backups/"


def _backup_info(key):
    m = re.match(r"backups/(\d{8})-(\d{6})-(.+)$", key)
    if not m:
        return None
    return datetime.strptime(m.group(1) + m.group(2), "%Y%m%d%H%M%S"), m.group(3)


def list_backups():
    """[(key, created datetime, kind)] newest first."""
    out = []
    for k in backend().keys(BACKUP_PREFIX):
        info = _backup_info(k)
        if info:
            out.append((k, info[0], info[1]))
    return sorted(out, key=lambda x: x[1], reverse=True)


@locked
def create_backup(kind="auto"):
    b = backend()
    docs = {k: v for k, v in b.all_docs().items() if not k.startswith(BACKUP_PREFIX)}
    key = f"{BACKUP_PREFIX}{now():%Y%m%d-%H%M%S}-{kind}"
    b.put(key, {"created": now_str(), "kind": kind, "count": len(docs), "docs": docs})
    for old_key, _, _ in list_backups()[KEEP_BACKUPS:]:
        b.delete(old_key)
    return key


@locked
def restore_backup(key):
    """Replace ALL records with the ones in the backup (a safety copy is taken first). Returns record count."""
    b = backend()
    snap = b.get(key, None)
    if not snap or "docs" not in snap:
        raise StorageError("Backup not found or unreadable.")
    create_backup("pre-restore")
    docs = snap["docs"]
    for k in b.all_keys():
        if not k.startswith(BACKUP_PREFIX) and k not in docs:
            b.delete(k)
    for k, v in docs.items():
        b.put(k, v)
    return len(docs)


def maybe_auto_backup():
    """Called once per browser session: makes a backup when the newest one is older than BACKUP_EVERY_HOURS."""
    if st.session_state.get("_backup_checked"):
        return None
    st.session_state["_backup_checked"] = True
    with _LOCK:
        existing = list_backups()
        if existing and now() - existing[0][1] < timedelta(hours=BACKUP_EVERY_HOURS):
            return None
        return create_backup("auto")


# ====================================================================== user reviews (public feedback, shared by all departments)
REVIEW_PREFIX = "reviews/"


def _clean_text(text, limit):
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", str(text)).strip()[:limit]


@locked
def add_review(name, role, dept, rating, comment):
    key = f"{REVIEW_PREFIX}{now():%Y%m%d%H%M%S%f}-{secrets.token_hex(2)}"
    backend().put(key, {"name": _clean_text(name, 60), "role": role, "dept": dept or "",
                        "rating": max(1, min(5, int(rating))), "comment": _clean_text(comment, 600), "created": now_str()})
    return key


def list_reviews(limit=200):
    """[(key, review)] newest first."""
    docs = sorted(backend().docs(REVIEW_PREFIX), key=lambda kv: kv[0], reverse=True)
    return docs[:limit]


def delete_review(key):
    if key.startswith(REVIEW_PREFIX):
        backend().delete(key)


# ====================================================================== departmental library (accession register + lending)
LIB_MSG = {                                    # (message templates shown to the librarian / reader; translated in the views)
    "no_book": "Accession number {0} was not found.",
    "not_in_library": "This book is marked as {0}, so it cannot be issued.",
    "reference": "This is a reference book — it can be read in the library only.",
    "already_issued": "This book is already issued to {0}.",
    "no_member": "Member {0} was not found. Add the member first.",
    "blocked": "This member is blocked.",
    "limit": "{0} has reached the limit of {1} book(s).",
    "overdue_block": "{0} has an overdue book. Return it first.",
    "fine_block": "{0} has an unpaid fine of ₹{1:.2f}. Collect or waive it first.",
    "hold_other": "This title is kept aside for {0} (reserved).",
    "issued": "Issued to {0}. Due on {1}.",
    "not_issued": "This book is not currently issued.",
    "returned": "Returned from {0}.",
    "renew_limit": "No more renewals allowed ({0}).",
    "renew_overdue": "An overdue book cannot be renewed. Return it and pay the fine.",
    "renew_hold": "This title is reserved by another reader, so it cannot be renewed.",
    "renewed": "Renewed. New due date: {0}.",
    "lost": "Marked as lost. Charge: ₹{0:.2f}.",
    "hold_exists": "You already have this title issued or reserved.",
    "hold_available": "A copy is available now — ask the librarian to issue it.",
    "hold_placed": "Reserved. The librarian will keep a copy aside when it is returned.",
}


def _lib_today():
    return now().date()


def _lib_date(text):
    try:
        return datetime.strptime(str(text)[:10], "%Y-%m-%d").date()
    except ValueError:
        return None


class LibraryStore:
    """Accession register, members, loans, reservations and book requests of ONE department."""

    def __init__(self, dept):
        self.dept = dept
        self.slug = slugify(dept)
        self.b = backend()
        self.p = f"departments/{self.slug}/library/"
        self._f = f"departments/{self.slug}/"

    # ---------------- versioning (lets the catalogue be cached safely) ----------------
    def _touch(self):
        self.b.put(self.p + "meta", {"v": secrets.token_hex(4)})

    def version(self):
        return (self.b.get(self.p + "meta", None) or {}).get("v", "0")

    # ---------------- settings ----------------
    def settings(self):
        s = json.loads(json.dumps(LIBRARY_DEFAULTS))
        for k, v in (self.b.get(self.p + "settings", None) or {}).items():
            if isinstance(v, dict) and isinstance(s.get(k), dict):
                s[k].update(v)
            else:
                s[k] = v
        return s

    def save_settings(self, settings):
        with _LOCK:
            self.b.put(self.p + "settings", settings)
            self._touch()

    # ---------------- books (one document per accession number) ----------------
    @staticmethod
    def clean_acc(raw):
        return re.sub(r"[^A-Z0-9._-]", "", str(raw).upper().replace(" ", ""))

    @staticmethod
    def clean_member(raw):
        return norm_roll(raw)

    def books(self):
        return sorted([d for _, d in self.b.docs(self.p + "books/")], key=lambda x: natural_key(x["accession_no"]))

    def get_book(self, acc):
        return self.b.get(self.p + "books/" + self.clean_acc(acc), None)

    def next_accession(self):
        prefix = self.settings().get("accession_prefix") or self.slug[:3].upper()
        nums = []
        for k in self.b.keys(self.p + "books/"):
            m = re.fullmatch(re.escape(prefix) + r"-(\d+)", k.rsplit("/", 1)[-1])
            if m:
                nums.append(int(m.group(1)))
        return f"{prefix}-{max(nums, default=0) + 1:05d}"

    def add_book(self, meta, acc=None):
        """Create one accession. `acc` empty = next number. Raises ValueError for a duplicate number."""
        with _LOCK:
            acc = self.clean_acc(acc or "") or self.next_accession()
            if self.get_book(acc):
                raise ValueError(acc)
            doc = {**meta, "accession_no": acc, "created_at": now_str()}
            doc.setdefault("status", "In library")
            doc.setdefault("lendable", doc.get("resource_type") != "Reference book")
            self.b.put(self.p + "books/" + acc, doc)
            self._touch()
            return acc

    def add_copies(self, acc, n):
        """n more copies of an existing title, each with its own accession number. Returns the new numbers."""
        with _LOCK:
            src = self.get_book(acc)
            made = []
            for _ in range(n):
                meta = {k: v for k, v in src.items() if k not in ("accession_no", "created_at", "ebook", "copy_no", "status")}
                meta["copy_no"] = str(len(self.copies_of(src)) + 1)
                made.append(self.add_book(meta))
            return made

    def update_book(self, acc, updates):
        with _LOCK:
            b = self.get_book(acc)
            if b is None:
                return None
            b.update(updates)
            self.b.put(self.p + "books/" + b["accession_no"], b)
            self._touch()
            return b

    def delete_book(self, acc):
        """Only a book that was never lent can be deleted (otherwise mark it Withdrawn to keep the history)."""
        with _LOCK:
            acc = self.clean_acc(acc)
            if any(l["accession_no"] == acc for l in self.loans()):
                return False
            self.b.delete(self.p + "books/" + acc)
            self.b.delete_file(f"{self._f}library/ebooks/{acc}.pdf")
            self._touch()
            return True

    @staticmethod
    def title_key(book):
        raw = "|".join(str(book.get(k, "")).lower().strip() for k in ("title", "authors", "edition"))
        return hashlib.md5(raw.encode("utf-8")).hexdigest()[:12]

    def copies_of(self, book):
        key = self.title_key(book)
        return [x for x in self.books() if self.title_key(x) == key]

    # ---------------- e-book (digital copy) ----------------
    def save_ebook(self, acc, filename, data, allow_download):
        acc = self.clean_acc(acc)
        self.b.put_file(f"{self._f}library/ebooks/{acc}.pdf", data, "application/pdf")
        self.update_book(acc, {"ebook": {"name": Path(filename).name, "size": len(data), "download": bool(allow_download)}})

    def read_ebook(self, acc):
        return self.b.get_file(f"{self._f}library/ebooks/{self.clean_acc(acc)}.pdf")

    # ---------------- members ----------------
    def members(self):
        return sorted([d for _, d in self.b.docs(self.p + "members/")], key=lambda x: natural_key(x["id"]))

    def get_member(self, mid):
        return self.b.get(self.p + "members/" + self.clean_member(mid), None)

    def save_member(self, member):
        with _LOCK:
            member = {**member, "id": self.clean_member(member["id"])}
            member.setdefault("status", "active")
            member.setdefault("joined", str(_lib_today()))
            self.b.put(self.p + "members/" + member["id"], member)
            self._touch()
            return member["id"]

    def import_members_from_roster(self):
        added = 0
        with _LOCK:
            for key, r in DeptStore(self.dept).roster().items():
                if not self.get_member(key):
                    self.save_member({"id": key, "name": r["name"], "type": "student", "semester": r.get("semester", "")})
                    added += 1
        return added

    def delete_member(self, mid):
        with _LOCK:
            if any(l["member_id"] == self.clean_member(mid) and not l.get("returned_on") for l in self.loans()):
                return False
            self.b.delete(self.p + "members/" + self.clean_member(mid))
            self._touch()
            return True

    # ---------------- loans ----------------
    def loans(self):
        return sorted([d for _, d in self.b.docs(self.p + "loans/")], key=lambda x: x["id"], reverse=True)

    def active_loans(self):
        return [l for l in self.loans() if not l.get("returned_on")]

    def loan_for_book(self, acc, loans=None):
        acc = self.clean_acc(acc)
        return next((l for l in (loans if loans is not None else self.active_loans()) if l["accession_no"] == acc), None)

    def fine_for(self, loan, end=None, book=None):
        s = self.settings()
        end = end or _lib_today()
        due = _lib_date(loan["due_on"])
        late = max(0, (end - due).days - int(s["grace_days"])) if due else 0
        fine = late * float(s["fine_per_day"])
        price = float((book or {}).get("price") or 0)
        if s["cap_fine_at_price"] and price > 0:
            fine = min(fine, price)
        return round(fine, 2)

    def unpaid_fines(self, mid, loans=None):
        mid = self.clean_member(mid)
        return round(sum(float(l.get("fine") or 0) for l in (loans if loans is not None else self.loans())
                         if l["member_id"] == mid and float(l.get("fine") or 0) > 0 and not l.get("fine_paid") and not l.get("fine_waived")), 2)

    def issue(self, acc, member_id, by):
        """Returns (ok, message key, args, loan)."""
        with _LOCK:
            s, acc, mid = self.settings(), self.clean_acc(acc), self.clean_member(member_id)
            book, member, active = self.get_book(acc), self.get_member(mid), self.active_loans()
            if not book:
                return False, "no_book", (acc,), None
            if book.get("status", "In library") != "In library":
                return False, "not_in_library", (book["status"],), None
            if not book.get("lendable", True):
                return False, "reference", (), None
            taken = self.loan_for_book(acc, active)
            if taken:
                return False, "already_issued", (taken["member_name"],), None
            if not member:
                return False, "no_member", (mid,), None
            if member.get("status", "active") != "active":
                return False, "blocked", (), None
            mine = [l for l in active if l["member_id"] == mid]
            limit = int(s["max_books"].get(member["type"], 3))
            if len(mine) >= limit:
                return False, "limit", (member["name"], limit), None
            today = _lib_today()
            if s["block_if_overdue"] and any(_lib_date(l["due_on"]) and _lib_date(l["due_on"]) < today for l in mine):
                return False, "overdue_block", (member["name"],), None
            unpaid = self.unpaid_fines(mid)
            if s["block_if_unpaid_fine"] and unpaid > 0:
                return False, "fine_block", (member["name"], unpaid), None
            key = self.title_key(book)
            ready = [h for h in self.holds() if h["title_key"] == key and h["status"] == "ready" and h["member_id"] != mid]
            if ready:
                return False, "hold_other", (ready[0]["member_name"],), None
            seq = max([int(l["id"].split("-")[-1]) for l in self.loans()], default=0) + 1
            due = today + timedelta(days=int(s["loan_days"].get(member["type"], 14)))
            loan = {"id": f"L-{seq:06d}", "accession_no": acc, "title": book["title"], "member_id": mid, "member_name": member["name"],
                    "member_type": member["type"], "issued_on": str(today), "due_on": str(due), "renewals": 0,
                    "returned_on": "", "fine": 0.0, "fine_paid": False, "fine_waived": False, "issued_by": by}
            self.b.put(self.p + "loans/" + loan["id"], loan)
            for h in self.holds():
                if h["title_key"] == key and h["member_id"] == mid and h["status"] in ("waiting", "ready"):
                    self.b.put(self.p + "holds/" + h["id"], {**h, "status": "done"})
            self._touch()
            return True, "issued", (member["name"], str(due)), loan

    def return_book(self, acc, by, collect_now=False):
        """Returns (ok, message key, args, loan, hold_for)  - hold_for = name of the reader whose reservation is now ready."""
        with _LOCK:
            acc = self.clean_acc(acc)
            loan, book = self.loan_for_book(acc), self.get_book(acc)
            if not loan:
                return False, "not_issued", (), None, None
            fine = self.fine_for(loan, book=book)
            loan = {**loan, "returned_on": str(_lib_today()), "returned_by": by, "fine": fine,
                    "fine_paid": bool(collect_now and fine > 0), "fine_waived": False}
            self.b.put(self.p + "loans/" + loan["id"], loan)
            hold_for = None
            key = self.title_key(book) if book else None
            waiting = sorted([h for h in self.holds() if h["title_key"] == key and h["status"] == "waiting"], key=lambda h: h["id"])
            if waiting:
                h = waiting[0]
                self.b.put(self.p + "holds/" + h["id"], {**h, "status": "ready",
                           "ready_until": str(_lib_today() + timedelta(days=int(self.settings()["hold_days"])))})
                hold_for = h["member_name"]
            self._touch()
            return True, "returned", (loan["member_name"],), loan, hold_for

    def renew(self, acc, by):
        with _LOCK:
            s, acc = self.settings(), self.clean_acc(acc)
            loan, book = self.loan_for_book(acc), self.get_book(acc)
            if not loan:
                return False, "not_issued", (), None
            if int(loan.get("renewals", 0)) >= int(s["max_renewals"]):
                return False, "renew_limit", (s["max_renewals"],), None
            due = _lib_date(loan["due_on"])
            if due and due < _lib_today():
                return False, "renew_overdue", (), None
            key = self.title_key(book) if book else None
            if any(h["title_key"] == key and h["status"] in ("waiting", "ready") and h["member_id"] != loan["member_id"] for h in self.holds()):
                return False, "renew_hold", (), None
            new_due = _lib_today() + timedelta(days=int(s["loan_days"].get(loan["member_type"], 14)))
            loan = {**loan, "due_on": str(new_due), "renewals": int(loan.get("renewals", 0)) + 1}
            self.b.put(self.p + "loans/" + loan["id"], loan)
            self._touch()
            return True, "renewed", (str(new_due),), loan

    def mark_lost(self, acc, by):
        with _LOCK:
            acc = self.clean_acc(acc)
            book = self.get_book(acc)
            charge = float((book or {}).get("price") or 0)
            loan = self.loan_for_book(acc)
            if loan:
                self.b.put(self.p + "loans/" + loan["id"], {**loan, "returned_on": str(_lib_today()), "returned_by": by, "lost": True,
                                                            "fine": charge, "fine_paid": False, "fine_waived": False})
            self.update_book(acc, {"status": "Lost"})
            return charge

    def settle_fine(self, loan_id, how):
        """how = 'paid' or 'waived'."""
        with _LOCK:
            loan = self.b.get(self.p + "loans/" + loan_id, None)
            if loan:
                loan["fine_paid" if how == "paid" else "fine_waived"] = True
                self.b.put(self.p + "loans/" + loan_id, loan)
                self._touch()

    # ---------------- reservations (holds) ----------------
    def holds(self):
        return sorted([d for _, d in self.b.docs(self.p + "holds/")], key=lambda h: h["id"])

    def place_hold(self, acc, member_id):
        with _LOCK:
            book, mid = self.get_book(acc), self.clean_member(member_id)
            member = self.get_member(mid)
            if not book or not member:
                return False, "no_member", (mid,)
            key = self.title_key(book)
            active = self.active_loans()
            copies = self.copies_of(book)
            if any(self.loan_for_book(c["accession_no"], active) and self.loan_for_book(c["accession_no"], active)["member_id"] == mid for c in copies) \
                    or any(h["title_key"] == key and h["member_id"] == mid and h["status"] in ("waiting", "ready") for h in self.holds()):
                return False, "hold_exists", ()
            if any(c.get("status", "In library") == "In library" and c.get("lendable", True) and not self.loan_for_book(c["accession_no"], active) for c in copies):
                return False, "hold_available", ()
            seq = max([int(h["id"].split("-")[-1]) for h in self.holds()], default=0) + 1
            hold = {"id": f"H-{seq:06d}", "title_key": key, "title": book["title"], "member_id": mid, "member_name": member["name"],
                    "placed_on": str(_lib_today()), "status": "waiting", "ready_until": ""}
            self.b.put(self.p + "holds/" + hold["id"], hold)
            self._touch()
            return True, "hold_placed", ()

    def cancel_hold(self, hold_id):
        with _LOCK:
            h = self.b.get(self.p + "holds/" + hold_id, None)
            if h:
                self.b.put(self.p + "holds/" + hold_id, {**h, "status": "cancelled"})
                self._touch()

    # ---------------- book requests (suggestions) ----------------
    def requests(self):
        return sorted([d for _, d in self.b.docs(self.p + "requests/")], key=lambda r: r["id"], reverse=True)

    def add_request(self, title, author, note, by):
        with _LOCK:
            seq = max([int(r["id"].split("-")[-1]) for r in self.requests()], default=0) + 1
            rid = f"R-{seq:05d}"
            self.b.put(self.p + "requests/" + rid, {"id": rid, "title": _clean_text(title, 200), "author": _clean_text(author, 120),
                                                    "note": _clean_text(note, 400), "requested_by": _clean_text(by, 80),
                                                    "date": str(_lib_today()), "status": "New", "remark": ""})
            return rid

    def update_request(self, rid, status, remark):
        with _LOCK:
            r = self.b.get(self.p + "requests/" + rid, None)
            if r:
                self.b.put(self.p + "requests/" + rid, {**r, "status": status, "remark": _clean_text(remark, 300)})


# ======================================================================
# AUTH — Authentication, role-based access control (RBAC), lockouts and audit log.
# ======================================================================
K_ACCOUNTS = "auth/accounts"
K_LOCKS = "auth/lockouts"
RESERVED_USERNAMES = {"admin", "administrator", "root"}


# ---------------------------------------------------------------- hashing
def hash_secret(secret, iterations=None):
    iterations = iterations or PBKDF2_ITERATIONS
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", secret.encode(), salt, iterations)
    return {"salt": salt.hex(), "hash": digest.hex(), "iterations": iterations}


def verify_secret(secret, rec):
    digest = hashlib.pbkdf2_hmac(
        "sha256", secret.encode(), bytes.fromhex(rec["salt"]), int(rec["iterations"])
    )
    return hmac.compare_digest(digest.hex(), rec["hash"])


@st.cache_resource
def _dummy_record():
    return hash_secret("dummy-value-for-constant-time-checks")


def password_problem(pw):
    if len(pw) < MIN_PASSWORD_LEN:
        return f"Password must be at least {MIN_PASSWORD_LEN} characters."
    if not any(c.isalpha() for c in pw) or not any(c.isdigit() for c in pw):
        return "Password must contain both letters and digits."
    return None


# ---------------------------------------------------------------- audit & lockouts
def audit(event, user="-", detail=""):
    backend().log(f"{now():%Y-%m-%d %H:%M:%S} | {event} | {user} | {detail}")


def read_audit(limit=60):
    return backend().read_log(limit)


def lock_remaining(key):
    rec = doc_get(K_LOCKS, {}).get(key)
    if not rec:
        return 0
    return max(0, int(rec.get("locked_until", 0) - time.time()))


@locked
def register_failure(key):
    locks = doc_get(K_LOCKS, {})
    rec = locks.get(key, {"count": 0, "locked_until": 0})
    rec["count"] += 1
    if rec["count"] >= MAX_FAILED_LOGINS:
        rec["locked_until"] = time.time() + LOCKOUT_MINUTES * 60
        rec["count"] = 0
    locks[key] = rec
    doc_put(K_LOCKS, locks)


@locked
def clear_failures(key):
    locks = doc_get(K_LOCKS, {})
    if key in locks:
        del locks[key]
        doc_put(K_LOCKS, locks)


# ---------------------------------------------------------------- accounts
def _load():
    data = doc_get(K_ACCOUNTS, {})
    data.setdefault("teachers", {})
    return data


@locked
def ensure_admin_bootstrap():
    """First run: create the admin account with a random password printed to the SERVER console."""
    data = _load()
    if data.get("admin"):
        return
    temp = secrets.token_urlsafe(9)
    rec = hash_secret(temp)
    rec["must_change"] = True
    data["admin"] = rec
    doc_put(K_ACCOUNTS, data)
    audit("admin_bootstrap", "system", "admin account created")
    bar = "=" * 64
    print(f"\n{bar}\n  FIRST RUN - administrator account created\n"
          f"  Username : admin\n  Password : {temp}\n"
          f"  (shown only once - you must change it at first login)\n{bar}\n", flush=True)


@locked
def apply_admin_reset_secret():
    """Recovery: if ADMIN_RESET_PASSWORD is set in Streamlit Secrets, make it the admin password.

    The admin must change it at next login. It is applied once per secret value (so changing the
    password later is not overwritten); put a different value in Secrets to reset again.
    """
    if st.session_state.get("_admin_reset_checked"):
        return
    st.session_state["_admin_reset_checked"] = True
    try:
        pw = st.secrets.get("ADMIN_RESET_PASSWORD")
    except Exception:  # no secrets configured
        return
    if not pw:
        return
    pw = str(pw)
    data = _load()
    done = data.get("admin_reset_marker")
    if done and verify_secret(pw, done):
        return
    if password_problem(pw):
        st.error("ADMIN_RESET_PASSWORD in Secrets is too weak: " + password_problem(pw))
        return
    rec = hash_secret(pw)
    rec["must_change"] = True
    data["admin"] = rec
    data["admin_reset_marker"] = hash_secret(pw)
    doc_put(K_ACCOUNTS, data)
    locks = doc_get(K_LOCKS, {})
    doc_put(K_LOCKS, {k: v for k, v in locks.items() if not k.startswith("login:*:")})
    audit("admin_password_reset", "system", "via Streamlit Secrets")


def list_teachers(dept):
    return sorted(_load()["teachers"].get(slugify(dept), {}).keys())


@locked
def add_teacher(dept, username, password):
    username = username.strip().lower()
    if not username or username in RESERVED_USERNAMES:
        return "Choose a different username."
    problem = password_problem(password)
    if problem:
        return problem
    data = _load()
    dept_accounts = data["teachers"].setdefault(slugify(dept), {})
    if username in dept_accounts:
        return "That username already exists in this department."
    rec = hash_secret(password)
    rec.update({"must_change": True, "created": datetime.now().isoformat(timespec="seconds")})
    dept_accounts[username] = rec
    doc_put(K_ACCOUNTS, data)
    audit("teacher_created", "admin", f"{dept}/{username}")
    return None


@locked
def reset_teacher_password(dept, username, password):
    problem = password_problem(password)
    if problem:
        return problem
    data = _load()
    acct = data["teachers"].get(slugify(dept), {}).get(username)
    if not acct:
        return "Account not found."
    rec = hash_secret(password)
    rec.update({"must_change": True, "created": acct.get("created", "")})
    data["teachers"][slugify(dept)][username] = rec
    doc_put(K_ACCOUNTS, data)
    clear_failures(f"login:{slugify(dept)}:{username}")
    audit("teacher_password_reset", "admin", f"{dept}/{username}")
    return None


@locked
def delete_teacher(dept, username):
    data = _load()
    data["teachers"].get(slugify(dept), {}).pop(username, None)
    doc_put(K_ACCOUNTS, data)
    audit("teacher_deleted", "admin", f"{dept}/{username}")


# ---------------------------------------------------------------- session / RBAC
def current_user():
    """Return the logged-in user dict (enforcing idle timeout) or None for students."""
    user = st.session_state.get("auth")
    if not user:
        return None
    if time.time() - user["last_active"] > SESSION_TIMEOUT_MIN * 60:
        audit("session_timeout", user["username"])
        st.session_state.pop("auth", None)
        st.session_state["flash"] = "⏱️ Your session expired. Please sign in again."
        return None
    user["last_active"] = time.time()
    return user


def is_admin(user):
    return bool(user) and user["role"] == "admin" and not user.get("must_change")


def can_manage(user, dept):
    """True only for the department's own teacher (or the admin) - never for students."""
    if not user or user.get("must_change") or not dept:
        return False
    if user["role"] == "admin":
        return True
    return user["role"] == "teacher" and user["dept"] == slugify(dept)


def login(username, password, dept):
    """Returns (ok, message)."""
    uname = username.strip().lower()
    if not uname or not password:
        return False, "Enter both username and password."
    is_admin_login = uname == "admin"
    if not is_admin_login and not dept:
        return False, "Select your department on the Home page first."
    scope = "*" if is_admin_login else slugify(dept)
    key = f"login:{scope}:{uname}"
    wait = lock_remaining(key)
    if wait:
        return False, f"Too many failed attempts. Try again in {max(1, wait // 60 + 1)} minute(s)."

    data = _load()
    rec = data.get("admin") if is_admin_login else data["teachers"].get(scope, {}).get(uname)
    ok = verify_secret(password, rec or _dummy_record()) and rec is not None
    if not ok:
        register_failure(key)
        audit("login_failed", uname, scope)
        return False, "Invalid username or password."

    clear_failures(key)
    st.session_state["auth"] = {
        "role": "admin" if is_admin_login else "teacher",
        "username": uname,
        "dept": None if is_admin_login else scope,
        "must_change": bool(rec.get("must_change")),
        "last_active": time.time(),
    }
    audit("login_ok", uname, scope)
    return True, "Signed in."


def logout():
    user = st.session_state.pop("auth", None)
    if user:
        audit("logout", user["username"])


@locked
def change_password(user, old, new):
    problem = password_problem(new)
    if problem:
        return problem
    data = _load()
    if user["role"] == "admin":
        rec = data.get("admin")
    else:
        rec = data["teachers"].get(user["dept"], {}).get(user["username"])
    if not rec or not verify_secret(old, rec):
        return "Current password is incorrect."
    if old == new:
        return "New password must differ from the current one."
    new_rec = hash_secret(new)
    new_rec["created"] = rec.get("created", "")
    if user["role"] == "admin":
        data["admin"] = new_rec
    else:
        data["teachers"][user["dept"]][user["username"]] = new_rec
    doc_put(K_ACCOUNTS, data)
    st.session_state["auth"]["must_change"] = False
    audit("password_changed", user["username"])
    return None


# ---------------------------------------------------------------- students (roster login)
def student_login(dept, roll, pin):
    """Roll number + PIN from the department roster. Returns (ok, message)."""
    store = DeptStore(dept)
    key_roll = store.norm_roll(roll)
    if not key_roll or not pin:
        return False, "Enter both roll number and PIN."
    lock_key = f"student:{store.slug}:{key_roll}"
    wait = lock_remaining(lock_key)
    if wait:
        return False, f"Too many failed attempts. Try again in {max(1, wait // 60 + 1)} minute(s)."
    rec = store.roster().get(key_roll)
    ok = verify_secret(pin, rec["pin"] if rec else _dummy_record())
    if not (rec and ok):
        register_failure(lock_key)
        audit("student_login_failed", key_roll, store.slug)
        return False, "Invalid roll number or PIN."
    clear_failures(lock_key)
    st.session_state["student"] = {"dept": store.slug, "roll": rec["roll"], "key": key_roll, "name": rec["name"],
                                   "semester": rec.get("semester", ""), "last_active": time.time()}
    audit("student_login_ok", key_roll, store.slug)
    return True, "Signed in."


def current_student(dept):
    """The signed-in student of THIS department (or None)."""
    s = st.session_state.get("student")
    if not s or not dept or s["dept"] != slugify(dept):
        return None
    if time.time() - s["last_active"] > STUDENT_SESSION_HOURS * 3600:
        st.session_state.pop("student", None)
        return None
    s["last_active"] = time.time()
    return s


def student_logout():
    st.session_state.pop("student", None)


# ======================================================================
# UI — Shared UI helpers: theme injection, hero banner, section banners, width kwargs.
# ======================================================================
# Streamlit renamed use_container_width -> width="stretch"; support both.
STRETCH = (
    {"width": "stretch"}
    if "width" in inspect.signature(st.button).parameters
    else {"use_container_width": True}
)


def apply_theme():
    # NEON_CSS already contains the cubes; EXTRA_CSS adds v2 widgets.
    st.markdown(NEON_CSS, unsafe_allow_html=True)
    st.markdown(EXTRA_CSS, unsafe_allow_html=True)
    if lang() == "bn":  # letter-spacing breaks Bengali conjuncts
        st.markdown("<style>h1,h2,h3,h4,h5,.stTabs [data-baseweb='tab']{letter-spacing:0 !important;}</style>", unsafe_allow_html=True)


def render_html(html, height):
    """Embed a small HTML/JS snippet. Uses st.iframe on new Streamlit, components.html on older versions."""
    if hasattr(st, "iframe"):
        st.iframe(html, height=height)
    else:
        components.html(html, height=height)


def render_hero(height=320):
    """Three.js banner."""
    html = ("<style>html,body{margin:0;height:100%;background:transparent;overflow:hidden}</style>"
            + THREE_HERO.replace("MOVE YOUR MOUSE · EXPLORE THE BRIDGE", tr("MOVE YOUR MOUSE · EXPLORE THE BRIDGE"))
            .replace("letter-spacing:4px", "letter-spacing:0" if lang() == "bn" else "letter-spacing:4px"))
    render_html(html, height)


def banner(title, subtitle=""):
    st.markdown(
        f"""
        <div style="padding:18px 22px;border-radius:20px;margin-bottom:10px;
             background:linear-gradient(120deg,rgba(255,46,151,.35),rgba(123,47,247,.35),rgba(0,229,255,.3));
             border:1px solid rgba(255,255,255,.25);box-shadow:0 14px 40px rgba(123,47,247,.45);
             transform:perspective(900px) rotateX(4deg);">
          <div style="font-family:Orbitron,sans-serif;font-size:1.5rem;font-weight:800;color:#fff;
               text-shadow:0 0 18px #ff2e97;">{title}</div>
          <div style="color:#d6f6ff;margin-top:4px;">{subtitle}</div>
        </div>
        """,
        unsafe_allow_html=True,
    )


# ---- page names (used for navigation + RBAC) ----
P_HOME = "🏠 Home"
P_TAKE = "📝 Take Assessment"
P_CARD = "🎓 My Report Card"
P_LOGIN = "🔐 Faculty Login"
P_MATERIALS = "📚 Study Materials"
P_UPLOAD = "📤 Upload Materials"
P_CREATOR = "✍️ Question Creator"
P_EVAL = "👨‍🏫 Evaluation"
P_ANALYTICS = "📊 Analytics"
P_ADMIN = "🛡️ Admin Console"
P_ACCOUNT = "⚙️ Account"

TEACHER_PAGES = {P_CREATOR, P_UPLOAD, P_EVAL, P_ANALYTICS}   # teacher/admin only
ADMIN_PAGES = {P_ADMIN}                             # admin only


def goto(page):
    """Request navigation on the next run (safe to call after the sidebar radio exists)."""
    st.session_state["_goto"] = page


def show_df(df, container=None):
    """Table with translated column headers (and PASS/FAIL, question-type values)."""
    d = df.rename(columns=lambda c: tr(c))
    seen, cols = {}, []                                  # two headings may translate to the same words: keep them distinct
    for c in d.columns:
        n = seen.get(c, 0)
        seen[c] = n + 1
        cols.append(c if n == 0 else c + " " * n)
    d.columns = cols
    for i in range(len(d.columns)):
        if d.iloc[:, i].dtype == object:
            d.isetitem(i, d.iloc[:, i].map(lambda v: tr(v) if v in ("PASS", "FAIL", "MCQ", "SHORT", "LONG", "CODE") else v))
    (container or st).dataframe(d, hide_index=True)

P_TESTS = "🧪 Tests"
P_ROSTER = "👥 Students"
TEACHER_PAGES |= {P_TESTS, P_ROSTER}

P_FAQ = "❓ FAQ"
P_REVIEWS = "⭐ Reviews & Feedback"


def render_footer():
    """Copyright line shown at the bottom of every page."""
    st.markdown(
        "<div class='site-footer'>"
        + trf("© {0} {1}. All rights reserved.", COPYRIGHT_YEAR, INSTITUTION_NAME)
        + "<br>"
        + trf("Developed and maintained by {0}, {1}.", DEVELOPER_NAME, DEVELOPER_ROLE)
        + "</div>",
        unsafe_allow_html=True,
    )

P_LIBRARY = "📖 Library"
P_LIBDESK = "🏛️ Library Desk"
P_LIBSTOCK = "🗂️ Library Stock"
TEACHER_PAGES |= {P_LIBDESK, P_LIBSTOCK}


# ======================================================================
# REPORT — Official report-card PDF (ReportLab).
# ======================================================================
_FONT_CANDIDATES = [
    "C:/Windows/Fonts/Nirmala.ttc",                      # Windows: Latin + Bengali/Devanagari
    "/usr/share/fonts/truetype/freefont/FreeSans.ttf",   # Linux (fonts-freefont-ttf): Latin + Bengali
    "/usr/share/fonts/truetype/noto/NotoSansBengali-Regular.ttf",
    "C:/Windows/Fonts/segoeui.ttf", "C:/Windows/Fonts/arial.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    "/Library/Fonts/Arial Unicode.ttf", "/System/Library/Fonts/Supplemental/Arial.ttf",
]


def _register_font():
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    for path in _FONT_CANDIDATES:
        if Path(path).exists():
            try:
                pdfmetrics.registerFont(TTFont("PortalSans", path, subfontIndex=0) if path.endswith(".ttc") else TTFont("PortalSans", path))
                return "PortalSans", True
            except Exception:
                continue
    return "Helvetica", False


def build_report_pdf(sub, dept):
    """Return the report card of a (finalised) submission as PDF bytes."""
    from reportlab.lib import colors
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.styles import ParagraphStyle
    from reportlab.lib.units import mm
    from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle

    font, unicode_ok = _register_font()

    def clean(text):
        text = str(text if text is not None else "")
        if not unicode_ok:
            text = text.encode("latin-1", "replace").decode("latin-1")
        return escape(text)

    navy, violet = colors.HexColor("#1b0a3d"), colors.HexColor("#7b2ff7")
    title = ParagraphStyle("t", fontName=font, fontSize=18, leading=22, textColor=navy, alignment=1)
    sub_t = ParagraphStyle("s", fontName=font, fontSize=11, leading=14, textColor=violet, alignment=1)
    body = ParagraphStyle("b", fontName=font, fontSize=9, leading=12)
    h2 = ParagraphStyle("h", fontName=font, fontSize=11, leading=14, textColor=navy, spaceBefore=8, spaceAfter=4)

    t = totals(sub)
    buf = io.BytesIO()
    doc = SimpleDocTemplate(buf, pagesize=A4, leftMargin=16 * mm, rightMargin=16 * mm,
                            topMargin=14 * mm, bottomMargin=14 * mm,
                            title=f"Report Card {sub['submission_id']}")
    story = [
        Paragraph(clean(INSTITUTION_NAME), title),
        Paragraph(clean(INSTITUTION_ADDRESS), ParagraphStyle("addr", parent=body, alignment=1, textColor=colors.grey)),
        Spacer(1, 1 * mm),
        Paragraph(f"Department of {clean(dept)}", sub_t),
        Spacer(1, 3 * mm),
        Paragraph("<b>OFFICIAL REPORT CARD</b>", ParagraphStyle("c", parent=sub_t, fontSize=14, textColor=navy)),
        Spacer(1, 5 * mm),
    ]

    info = [
        ["Student Name", clean(sub["student_name"]), "Roll No.", clean(sub["roll_no"])],
        ["Submission ID", clean(sub["submission_id"]), "Report ID", f"RC-{clean(sub['submission_id'])}"],
        ["Submitted", clean(sub["timestamp"]), "Evaluated", clean(sub.get("evaluated_at", "-"))],
        ["Evaluator", clean(sub.get("evaluated_by", "-")), "Department", clean(dept)],
        ["Assessment", clean(sub.get("test_title") or "-"), "", ""],
    ]
    it = Table([[Paragraph(f"<b>{a}</b>" if i % 2 == 0 else a, body) for i, a in enumerate(row)] for row in info],
               colWidths=[30 * mm, 55 * mm, 28 * mm, 55 * mm])
    it.setStyle(TableStyle([
        ("GRID", (0, 0), (-1, -1), .4, colors.HexColor("#b9a8e8")),
        ("BACKGROUND", (0, 0), (0, -1), colors.HexColor("#efe9ff")),
        ("BACKGROUND", (2, 0), (2, -1), colors.HexColor("#efe9ff")),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
    ]))
    story += [it, Paragraph("Marks Statement", h2)]

    rows = [["Q.No", "Question / Topic", "Type", "Max", "Awarded", "Faculty Remark"]]
    for q in sub["paper"]:
        qid = str(q["id"])
        topic = clean(q["question"][:110] + ("…" if len(q["question"]) > 110 else ""))
        if q.get("identifier"):
            topic = f"<b>{clean(q['identifier'])}</b><br/>{topic}"
        awarded = min(float(sub["marks"].get(qid, 0) or 0), float(q["max_marks"]))
        rows.append([
            Paragraph(clean(q["number"]), body), Paragraph(topic, body),
            Paragraph(clean(QUESTION_TYPES.get(q["type"], q["type"]).split(" ")[0]), body),
            f"{q['max_marks']:.1f}", f"{awarded:.1f}",
            Paragraph(clean(sub.get("remarks", {}).get(qid, "")), body),
        ])
    rows.append(["", Paragraph("<b>TOTAL</b>", body), "", f"{t['max']:.1f}", f"{t['obtained']:.1f}", ""])
    mt = Table(rows, colWidths=[12 * mm, 58 * mm, 25 * mm, 12 * mm, 17 * mm, 46 * mm], repeatRows=1)
    mt.setStyle(TableStyle([
        ("FONTNAME", (0, 0), (-1, -1), font), ("FONTSIZE", (0, 0), (-1, -1), 9),
        ("BACKGROUND", (0, 0), (-1, 0), navy), ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
        ("GRID", (0, 0), (-1, -1), .4, colors.HexColor("#b9a8e8")),
        ("ROWBACKGROUNDS", (0, 1), (-1, -2), [colors.white, colors.HexColor("#f7f3ff")]),
        ("BACKGROUND", (0, -1), (-1, -1), colors.HexColor("#efe9ff")),
        ("ALIGN", (3, 0), (4, -1), "CENTER"), ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
    ]))
    story += [mt, Spacer(1, 5 * mm)]

    res_col = colors.HexColor("#0a8f5a") if t["passed"] else colors.HexColor("#c0143c")
    summ = Table([[
        Paragraph(f"<b>Total</b><br/>{t['obtained']:.1f} / {t['max']:.1f}", body),
        Paragraph(f"<b>Percentage</b><br/>{t['percent']:.1f}%", body),
        Paragraph(f"<b>Grade</b><br/>{clean(t['grade'])} ({clean(t['grade_desc'])})", body),
        Paragraph(f"<b>Result</b><br/><font color='{res_col.hexval()}'><b>{'PASS' if t['passed'] else 'FAIL'}</b></font>", body),
    ]], colWidths=[43 * mm] * 4)
    summ.setStyle(TableStyle([
        ("BOX", (0, 0), (-1, -1), 1.2, violet), ("INNERGRID", (0, 0), (-1, -1), .4, violet),
        ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#f7f3ff")),
        ("TOPPADDING", (0, 0), (-1, -1), 8), ("BOTTOMPADDING", (0, 0), (-1, -1), 8),
    ]))
    story.append(summ)

    if sub.get("overall_feedback"):
        story += [Paragraph("Overall Feedback", h2), Paragraph(clean(sub["overall_feedback"]), body)]

    sig = Table([["", ""], ["Evaluator's Signature", "Head of Department"]], colWidths=[85 * mm, 85 * mm], rowHeights=[16 * mm, 6 * mm])
    sig.setStyle(TableStyle([("LINEABOVE", (0, 1), (0, 1), .6, colors.black), ("LINEABOVE", (1, 1), (1, 1), .6, colors.black),
                             ("FONTNAME", (0, 0), (-1, -1), font), ("FONTSIZE", (0, 0), (-1, -1), 8),
                             ("ALIGN", (0, 0), (-1, -1), "CENTER")]))
    story += [Spacer(1, 12 * mm), sig, Spacer(1, 4 * mm),
              Paragraph("<i>This is a computer-generated report card issued after faculty evaluation was finalised.</i>",
                        ParagraphStyle("f", parent=body, fontSize=7, alignment=1, textColor=colors.grey))]
    doc.build(story)
    return buf.getvalue()


def build_report_html(sub, dept):
    """Bilingual (English / বাংলা) report card as a printable HTML page. Browsers draw Bengali correctly."""
    e = html_escape
    t = totals(sub)
    bn_dept = DEPT_BN.get(dept, "")

    def lab(en, bn):
        return f"{e(en)} <span class='bn'>/ {e(bn)}</span>"

    info = [
        (lab("Student Name", "শিক্ষার্থীর নাম"), e(sub["student_name"]), lab("Roll No.", "রোল নং"), e(sub["roll_no"])),
        (lab("Submission ID", "জমার আইডি"), e(sub["submission_id"]), lab("Report ID", "রিপোর্ট আইডি"), "RC-" + e(sub["submission_id"])),
        (lab("Submitted", "জমা দেওয়ার সময়"), e(sub["timestamp"]), lab("Evaluated", "মূল্যায়নের সময়"), e(sub.get("evaluated_at", "-"))),
        (lab("Evaluator", "মূল্যায়নকারী"), e(sub.get("evaluated_by", "-")), lab("Department", "বিভাগ"), e(dept) + (f" / {e(bn_dept)}" if bn_dept else "")),
        (lab("Assessment", "মূল্যায়নের নাম"), e(sub.get("test_title") or "-"), "", ""),
    ]
    info_rows = "".join(f"<tr><th>{a}</th><td>{b}</td><th>{c}</th><td>{d}</td></tr>" for a, b, c, d in info)

    rows = ""
    for q in sub["paper"]:
        qid = str(q["id"])
        got = min(float(sub["marks"].get(qid, 0) or 0), float(q["max_marks"]))
        topic = (f"<b>{e(q['identifier'])}</b><br>" if q.get("identifier") else "") + e(q["question"][:160] + ("…" if len(q["question"]) > 160 else ""))
        rows += (f"<tr><td>{e(q['number'])}</td><td>{topic}</td><td>{e(q['type'].upper())}</td>"
                 f"<td class='c'>{q['max_marks']:.1f}</td><td class='c'>{got:.1f}</td><td>{e(sub.get('remarks', {}).get(qid, ''))}</td></tr>")
    rows += (f"<tr class='tot'><td></td><td><b>{lab('TOTAL', 'মোট')}</b></td><td></td>"
             f"<td class='c'>{t['max']:.1f}</td><td class='c'>{t['obtained']:.1f}</td><td></td></tr>")
    result = "<b class='ok'>PASS / পাস</b>" if t["passed"] else "<b class='bad'>FAIL / ফেল</b>"
    feedback = (f"<h3>{lab('Overall Feedback', 'সামগ্রিক মন্তব্য')}</h3><p>{e(sub['overall_feedback'])}</p>" if sub.get("overall_feedback") else "")

    return f"""<!DOCTYPE html><html lang="bn"><head><meta charset="utf-8">
<title>Report Card {e(sub['submission_id'])}</title>
<style>
 @page {{ size: A4; margin: 14mm; }}
 body {{ font-family: 'Noto Sans Bengali','Nirmala UI','Vrinda','Segoe UI',Arial,sans-serif; color:#1b0a3d; max-width:190mm; margin:0 auto; padding:10px; }}
 h1 {{ text-align:center; margin:0; font-size:22px; }} .addr {{ text-align:center; color:#666; font-size:12px; }}
 h2 {{ text-align:center; color:#7b2ff7; font-size:15px; margin:6px 0; }} h2.t {{ color:#1b0a3d; font-size:18px; margin:10px 0 14px; }}
 h3 {{ font-size:14px; margin:14px 0 4px; }} .bn {{ color:#444; font-weight:normal; }}
 table {{ width:100%; border-collapse:collapse; font-size:12.5px; margin-bottom:10px; }}
 th,td {{ border:1px solid #b9a8e8; padding:5px 7px; vertical-align:top; text-align:left; }}
 .info th {{ background:#efe9ff; width:20%; }} .m th {{ background:#1b0a3d; color:#fff; }} .m tr.tot td {{ background:#efe9ff; }}
 .m th .bn {{ color:#e9e4ff; }} .c {{ text-align:center; }} .sum td {{ background:#f7f3ff; text-align:center; padding:10px; font-size:14px; }}
 .ok {{ color:#0a8f5a; }} .bad {{ color:#c0143c; }}
 .sig {{ display:flex; justify-content:space-between; margin-top:60px; font-size:12px; }} .sig div {{ width:44%; border-top:1px solid #000; text-align:center; padding-top:4px; }}
 .foot {{ text-align:center; color:#888; font-size:10.5px; margin-top:18px; }}
 .noprint {{ text-align:center; margin:10px; }} button {{ padding:8px 18px; font-size:14px; }}
 @media print {{ .noprint {{ display:none; }} }}
</style></head><body>
<div class="noprint"><button onclick="window.print()">🖨️ Print / Save as PDF</button></div>
<h1>{e(INSTITUTION_NAME)} <span class="bn">/ প্রভু জগদ্বন্ধু কলেজ</span></h1>
<div class="addr">{e(INSTITUTION_ADDRESS)}</div>
<h2>Department of {e(dept)}{(" / " + e(bn_dept) + " বিভাগ") if bn_dept else ""}</h2>
<h2 class="t">OFFICIAL REPORT CARD <span class="bn">/ অফিসিয়াল রিপোর্ট কার্ড</span></h2>
<table class="info">{info_rows}</table>
<h3>{lab("Marks Statement", "নম্বরের বিবরণ")}</h3>
<table class="m"><tr><th>{lab("Q.No", "প্রশ্ন নং")}</th><th>{lab("Question / Topic", "প্রশ্ন / বিষয়")}</th><th>{lab("Type", "ধরন")}</th>
<th>{lab("Max", "পূর্ণমান")}</th><th>{lab("Awarded", "প্রাপ্ত")}</th><th>{lab("Faculty Remark", "শিক্ষকের মন্তব্য")}</th></tr>{rows}</table>
<table class="sum"><tr><td><b>{lab("Total", "মোট")}</b><br>{t['obtained']:.1f} / {t['max']:.1f}</td>
<td><b>{lab("Percentage", "শতকরা")}</b><br>{t['percent']:.1f}%</td>
<td><b>{lab("Grade", "গ্রেড")}</b><br>{e(t['grade'])} ({e(t['grade_desc'])})</td>
<td><b>{lab("Result", "ফলাফল")}</b><br>{result}</td></tr></table>
{feedback}
<div class="sig"><div>{lab("Evaluator's Signature", "মূল্যায়নকারীর স্বাক্ষর")}</div><div>{lab("Head of Department", "বিভাগীয় প্রধান")}</div></div>
<div class="foot">This is a computer-generated report card issued after faculty evaluation was finalised.<br>
এটি শিক্ষকের মূল্যায়ন চূড়ান্ত হওয়ার পর কম্পিউটার-উৎপন্ন রিপোর্ট কার্ড।</div>
</body></html>"""


# ======================================================================
# THEME — Visual theme: neon CSS, floating 3D cubes and the Three.js hero banner.
# ======================================================================
NEON_CSS = """
<style>
@import url('https://fonts.googleapis.com/css2?family=Orbitron:wght@600;800&family=Poppins:wght@300;400;600&family=Noto+Sans+Bengali:wght@400;600;700&display=swap');

:root{
  --c1:#ff2e97; --c2:#7b2ff7; --c3:#00e5ff; --c4:#ffd400; --c5:#00ff9d;
}

/* ---------- Animated gradient backdrop ---------- */
.stApp{
  background: linear-gradient(135deg,#0b0420,#1a0638,#05172e,#2a0845,#031c2e);
  background-size: 400% 400%;
  animation: bgShift 22s ease infinite;
  font-family:'Poppins','Noto Sans Bengali',sans-serif;
}
@keyframes bgShift{0%{background-position:0% 50%}50%{background-position:100% 50%}100%{background-position:0% 50%}}
[data-testid="stHeader"]{background:transparent;}
.block-container{position:relative;z-index:2;padding-top:1.5rem;}

/* ---------- Floating 3D cubes in background ---------- */
.scene3d{position:fixed;inset:0;perspective:900px;z-index:0;pointer-events:none;overflow:hidden;}
[data-testid="stFileUploader"] [data-testid="stFileChip"] button,[data-testid="stFileUploader"] [data-testid="stFileUploaderFile"] button,
[data-testid="stFileUploaderDeleteBtn"] button{background:rgba(255,46,151,.45) !important;box-shadow:none !important;
  border-radius:50% !important;min-width:26px;min-height:26px;padding:0 !important;}
[data-testid="stFileUploader"] [data-testid="stFileChip"] button *,[data-testid="stFileUploaderDeleteBtn"] button *{color:#fff !important;}
[data-testid="stFileUploader"] [data-testid="stFileChip"] button svg,[data-testid="stFileUploader"] [data-testid="stFileChip"] button svg *,
[data-testid="stFileUploaderDeleteBtn"] button svg,[data-testid="stFileUploaderDeleteBtn"] button svg *{fill:none !important;stroke:#fff !important;stroke-width:2.2;}
.cube{position:absolute;width:60px;height:60px;transform-style:preserve-3d;
      animation:spin 14s linear infinite, floaty 9s ease-in-out infinite;}
.cube div{position:absolute;width:60px;height:60px;border:2px solid;opacity:.55;
          box-shadow:0 0 18px currentColor, inset 0 0 18px currentColor;}
.cube div:nth-child(1){transform:translateZ(30px)}
.cube div:nth-child(2){transform:rotateY(90deg) translateZ(30px)}
.cube div:nth-child(3){transform:rotateY(180deg) translateZ(30px)}
.cube div:nth-child(4){transform:rotateY(-90deg) translateZ(30px)}
.cube div:nth-child(5){transform:rotateX(90deg) translateZ(30px)}
.cube div:nth-child(6){transform:rotateX(-90deg) translateZ(30px)}
.cube.a{left:6%;top:18%;color:var(--c1);animation-duration:12s,8s}
.cube.b{left:88%;top:12%;color:var(--c3);animation-duration:17s,10s;transform:scale(1.5)}
.cube.c{left:80%;top:68%;color:var(--c4);animation-duration:15s,7s}
.cube.d{left:10%;top:72%;color:var(--c5);animation-duration:20s,11s;transform:scale(1.8)}
.cube.e{left:50%;top:88%;color:var(--c2);animation-duration:13s,9s}
.cube div{border-color:currentColor;}
@keyframes spin{from{transform:rotateX(0) rotateY(0) rotateZ(0)}to{transform:rotateX(360deg) rotateY(720deg) rotateZ(360deg)}}
@keyframes floaty{0%,100%{margin-top:0}50%{margin-top:-50px}}

/* ---------- Typography ---------- */
h1,h2,h3,h4,h5{font-family:'Orbitron','Noto Sans Bengali',sans-serif !important;letter-spacing:.5px;}
h1{
  background:linear-gradient(90deg,var(--c1),var(--c4),var(--c3),var(--c1));
  background-size:300% auto;-webkit-background-clip:text;background-clip:text;
  -webkit-text-fill-color:transparent;animation:shine 6s linear infinite;
  text-shadow:0 0 30px rgba(255,46,151,.35);
}
@keyframes shine{to{background-position:300% center}}
h2,h3{color:var(--c3) !important;text-shadow:0 0 14px rgba(0,229,255,.55);}
h4{color:#ffb3e1 !important;text-shadow:0 0 10px rgba(255,46,151,.5);}
p,li,label,span,.stMarkdown,[data-testid="stWidgetLabel"] p,[data-testid="stCaptionContainer"]{color:#e9e4ff;}
hr{border:none !important;height:2px !important;
   background:linear-gradient(90deg,transparent,var(--c1),var(--c3),var(--c4),transparent) !important;
   box-shadow:0 0 12px var(--c1);}

/* ---------- Tabs ---------- */
.stTabs [data-baseweb="tab-list"]{gap:10px;background:rgba(255,255,255,.04);padding:8px;border-radius:16px;
  border:1px solid rgba(255,255,255,.12);backdrop-filter:blur(10px);}
.stTabs [data-baseweb="tab"]{border-radius:12px;padding:10px 18px;color:#cfc4ff;
  transition:all .3s;transform-style:preserve-3d;}
.stTabs [data-baseweb="tab"]:hover{transform:translateY(-4px) rotateX(12deg);color:#fff;
  background:rgba(123,47,247,.35);box-shadow:0 8px 20px rgba(123,47,247,.5);}
.stTabs [aria-selected="true"]{background:linear-gradient(135deg,var(--c1),var(--c2)) !important;
  color:#fff !important;box-shadow:0 0 22px rgba(255,46,151,.7);}
.stTabs [data-baseweb="tab-highlight"],.stTabs [data-baseweb="tab-border"]{display:none;}

/* ---------- Inputs (glass) ---------- */
/* wrappers must be dark too, otherwise white text sits on a white box */
[data-baseweb="input"],[data-baseweb="base-input"],[data-baseweb="textarea"],
.stTextInput>div>div,.stTextArea>div>div,.stNumberInput>div>div{
  background:#1b0a3d !important;border-radius:12px !important;}
.stTextInput input,.stTextArea textarea,.stNumberInput input,
[data-baseweb="input"] input,[data-baseweb="textarea"] textarea,[data-baseweb="base-input"] input,
[data-baseweb="select"] *{
  background:#1b0a3d !important;color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;
  caret-color:#00e5ff !important;}
.stTextInput input::placeholder,.stTextArea textarea::placeholder,.stNumberInput input::placeholder{
  color:#9d8fd1 !important;-webkit-text-fill-color:#9d8fd1 !important;opacity:1 !important;}
.stNumberInput button{background:#2a1260 !important;color:#fff !important;}
.stTextInput input,.stTextArea textarea,.stNumberInput input,[data-baseweb="select"]>div{
  background:#1b0a3d !important;color:#fff !important;
  border:1px solid rgba(0,229,255,.35) !important;border-radius:12px !important;
  backdrop-filter:blur(8px);transition:all .3s;}
.stTextInput input:focus,.stTextArea textarea:focus,.stNumberInput input:focus{
  border-color:var(--c1) !important;box-shadow:0 0 0 2px rgba(255,46,151,.45),0 0 25px rgba(255,46,151,.45) !important;
  transform:translateY(-2px);}
[data-baseweb="popover"] ul{background:#1a0638 !important;}
[data-baseweb="popover"] li{color:#fff !important;}
[data-testid="stFileUploader"] section{background:rgba(255,255,255,.05);border:2px dashed var(--c3);
  border-radius:16px;transition:all .3s;}
[data-testid="stFileUploader"] section:hover{border-color:var(--c1);box-shadow:0 0 25px rgba(255,46,151,.5);
  transform:perspective(600px) rotateX(3deg) scale(1.01);}
[data-testid="stFileUploader"] section *{color:#e9e4ff !important;}
/* Upload / Browse button inside the uploader */
[data-testid="stFileUploader"] button,
[data-testid="stFileUploaderDropzone"] button{
  background:linear-gradient(135deg,#ff2e97,#7b2ff7) !important;
  border:none !important;border-radius:12px !important;
  box-shadow:0 5px 0 #4a1a8f,0 8px 20px rgba(123,47,247,.5) !important;transition:all .25s;}
[data-testid="stFileUploader"] button *,
[data-testid="stFileUploaderDropzone"] button *{color:#ffffff !important;fill:#ffffff !important;
  -webkit-text-fill-color:#ffffff !important;font-weight:600;}
[data-testid="stFileUploader"] button:hover,
[data-testid="stFileUploaderDropzone"] button:hover{
  transform:translateY(-3px);box-shadow:0 8px 0 #4a1a8f,0 14px 26px rgba(255,46,151,.6) !important;}
/* uploaded file name rows + delete (x) button */
[data-testid="stFileUploaderFile"],[data-testid="stFileChip"]{
  background:rgba(27,10,61,.9) !important;border-radius:12px;border:1px solid rgba(0,229,255,.4);}
[data-testid="stFileUploaderFile"] *,[data-testid="stFileChip"] *{color:#ffffff !important;}
[data-testid="stFileUploaderDeleteBtn"] button{background:transparent !important;box-shadow:none !important;}

/* ---------- Radio options as 3D cards ---------- */
.stRadio [role="radiogroup"] label{background:rgba(255,255,255,.06);border:1px solid rgba(255,255,255,.15);
  border-radius:14px;padding:10px 16px;margin-bottom:8px;transition:all .25s;transform-style:preserve-3d;}
.stRadio [role="radiogroup"] label:hover{transform:perspective(600px) translateZ(14px) rotateY(-4deg) translateX(6px);
  background:linear-gradient(90deg,rgba(255,46,151,.3),rgba(0,229,255,.25));
  box-shadow:0 10px 25px rgba(0,229,255,.35);border-color:var(--c3);}

/* ---------- Buttons ---------- */
.stButton>button,.stFormSubmitButton>button,.stDownloadButton>button{
  background:linear-gradient(135deg,var(--c1),var(--c2),var(--c3));background-size:250% 250%;
  color:#fff !important;font-weight:600;border:none;border-radius:14px;padding:.7rem 1rem;
  box-shadow:0 8px 0 #4a1a8f,0 14px 30px rgba(123,47,247,.55);
  transition:all .25s;animation:btnflow 5s ease infinite;}
@keyframes btnflow{0%{background-position:0% 50%}50%{background-position:100% 50%}100%{background-position:0% 50%}}
.stButton>button:hover,.stFormSubmitButton>button:hover,.stDownloadButton>button:hover{
  transform:translateY(-4px) scale(1.02);box-shadow:0 12px 0 #4a1a8f,0 22px 40px rgba(255,46,151,.6);color:#fff !important;}
.stButton>button:active,.stFormSubmitButton>button:active{transform:translateY(6px);box-shadow:0 2px 0 #4a1a8f,0 4px 12px rgba(0,0,0,.5);}
.stButton>button[kind="primary"]{background:linear-gradient(135deg,var(--c4),var(--c1),var(--c2));
  box-shadow:0 8px 0 #8a1450,0 14px 34px rgba(255,46,151,.65);animation:btnflow 4s ease infinite, pulse 2.2s infinite;}
@keyframes pulse{0%,100%{filter:brightness(1)}50%{filter:brightness(1.25)}}

/* ---------- Metrics as tilted 3D cards ---------- */
[data-testid="stMetric"]{background:linear-gradient(145deg,rgba(123,47,247,.35),rgba(0,229,255,.18));
  border:1px solid rgba(255,255,255,.25);border-radius:18px;padding:16px 18px;
  transform:perspective(800px) rotateX(6deg) rotateY(-6deg);transition:all .4s;
  box-shadow:0 18px 35px rgba(0,0,0,.5),0 0 25px rgba(123,47,247,.45);}
[data-testid="stMetric"]:hover{transform:perspective(800px) rotateX(0) rotateY(0) translateY(-8px) scale(1.04);
  box-shadow:0 26px 45px rgba(0,0,0,.55),0 0 40px rgba(0,229,255,.7);}
[data-testid="stMetricValue"]{color:var(--c4) !important;text-shadow:0 0 14px rgba(255,212,0,.7);
  font-family:'Orbitron',sans-serif;}
[data-testid="stMetricLabel"] *{color:#bfe9ff !important;}

/* ---------- Alerts ---------- */
[data-testid="stAlert"]{border-radius:16px;backdrop-filter:blur(10px);border:1px solid rgba(255,255,255,.2);
  animation:slideIn .6s ease both;}
@keyframes slideIn{from{opacity:0;transform:translateX(-40px) rotateY(25deg)}to{opacity:1;transform:none}}
[data-testid="stAlert"] *{color:#fff !important;}
/* dark tinted alert boxes so white text is readable */
[data-testid="stAlert"],[data-testid="stAlert"]>div,[data-testid="stAlert"] [data-baseweb="notification"]{
  background:rgba(27,10,61,.92) !important;border:1px solid rgba(0,229,255,.55) !important;
  border-left:6px solid #00e5ff !important;box-shadow:0 0 20px rgba(0,229,255,.3);}
[data-testid="stAlert"]:has([data-testid="stAlertContentSuccess"]),
[data-testid="stAlert"]:has([data-testid="stAlertContentSuccess"])>div{
  background:rgba(0,70,45,.9) !important;border-color:#00ff9d !important;box-shadow:0 0 20px rgba(0,255,157,.35);}
[data-testid="stAlert"]:has([data-testid="stAlertContentWarning"]),
[data-testid="stAlert"]:has([data-testid="stAlertContentWarning"])>div{
  background:rgba(90,65,0,.9) !important;border-color:#ffd400 !important;box-shadow:0 0 20px rgba(255,212,0,.35);}
[data-testid="stAlert"]:has([data-testid="stAlertContentError"]),
[data-testid="stAlert"]:has([data-testid="stAlertContentError"])>div{
  background:rgba(95,10,45,.92) !important;border-color:#ff2e97 !important;box-shadow:0 0 20px rgba(255,46,151,.4);}
[data-testid="stAlert"] ::selection{background:#ff2e97;color:#fff;}

/* ---------- Forms & expanders ---------- */
[data-testid="stForm"]{background:rgba(255,255,255,.04);border:1px solid rgba(255,46,151,.4);
  border-radius:20px;box-shadow:0 0 30px rgba(255,46,151,.25);}
</style>

<div class="scene3d">
  <div class="cube a"><div></div><div></div><div></div><div></div><div></div><div></div></div>
  <div class="cube b"><div></div><div></div><div></div><div></div><div></div><div></div></div>
  <div class="cube c"><div></div><div></div><div></div><div></div><div></div><div></div></div>
  <div class="cube d"><div></div><div></div><div></div><div></div><div></div><div></div></div>
  <div class="cube e"><div></div><div></div><div></div><div></div><div></div><div></div></div>
</div>
"""

EXTRA_CSS = """
<style>
/* ---------- v2 additions: sidebar, expanders, tables, code, progress ---------- */
[data-testid="stSidebar"]{background:linear-gradient(180deg,#14072e,#0a1030 60%,#1a0638);
  border-right:1px solid rgba(0,229,255,.35);box-shadow:0 0 30px rgba(123,47,247,.4);}
[data-testid="stSidebar"] *{color:#e9e4ff;}
[data-testid="stSidebar"] .stRadio [role="radiogroup"] label{padding:8px 12px;margin-bottom:6px;}
[data-testid="stSidebar"] .stRadio [role="radiogroup"] label:hover{transform:perspective(600px) translateZ(8px) translateX(5px);}
[data-testid="stExpander"]{background:rgba(255,255,255,.05);border:1px solid rgba(0,229,255,.3) !important;
  border-radius:16px;overflow:hidden;}
[data-testid="stExpander"] summary,[data-testid="stExpander"] summary *{color:#fff !important;}
pre,code{background:#120628 !important;color:#7dffcf !important;border-radius:10px;}
[data-testid="stCode"] pre{border:1px solid rgba(0,255,157,.35);}
[data-testid="stProgress"]>div>div{background:rgba(255,255,255,.12) !important;}
[data-testid="stProgress"] div[role="progressbar"]>div{background:linear-gradient(90deg,#ff2e97,#ffd400,#00ff9d) !important;}
[data-testid="stDataFrame"]{border:1px solid rgba(0,229,255,.4);border-radius:14px;overflow:hidden;
  box-shadow:0 0 22px rgba(0,229,255,.25);}
[data-testid="stCheckbox"] label span{color:#e9e4ff !important;}
.stSelectbox [data-baseweb="select"] *{color:#fff !important;}
[data-testid="stVerticalBlockBorderWrapper"]{border-color:rgba(0,229,255,.35) !important;border-radius:16px;}
.pin-card{margin:14px 0;padding:22px;border-radius:20px;text-align:center;
  background:linear-gradient(135deg,rgba(255,212,0,.25),rgba(255,46,151,.3),rgba(123,47,247,.35));
  border:2px solid #ffd400;box-shadow:0 0 40px rgba(255,212,0,.5);
  transform:perspective(900px) rotateX(5deg);}
.pin-card .pin{font-family:Orbitron,sans-serif;font-size:2.6rem;letter-spacing:12px;color:#fff;
  text-shadow:0 0 22px #ffd400;}
.dept-card{padding:26px;border-radius:22px;margin:10px 0 18px;
  background:linear-gradient(135deg,rgba(255,46,151,.28),rgba(123,47,247,.32),rgba(0,229,255,.25));
  border:1px solid rgba(255,255,255,.3);box-shadow:0 18px 45px rgba(123,47,247,.5);
  transform:perspective(1000px) rotateX(3deg);}
.role-chip{display:inline-block;padding:3px 12px;border-radius:999px;font-size:.8rem;font-weight:600;
  background:linear-gradient(90deg,#00ff9d,#00e5ff);color:#06122a !important;}
.role-chip.student{background:linear-gradient(90deg,#ffd400,#ff2e97);}

/* ---------- v3 fixes: metric numbers, expander headers, charts, Bengali font ---------- */
[data-testid="stMetricValue"],[data-testid="stMetricValue"] *{font-size:1.6rem !important;white-space:normal !important;
  overflow:visible !important;text-overflow:clip !important;line-height:1.2 !important;}
[data-testid="stMetric"]{overflow:visible !important;}
[data-testid="stExpander"] summary,[data-testid="stExpander"] details>summary{background:rgba(27,10,61,.95) !important;border-radius:14px;}
[data-testid="stExpander"] details{background:transparent !important;}
[data-testid="stVegaLiteChart"],[data-testid="stArrowVegaLiteChart"]{background:#ffffff;border-radius:14px;padding:10px;
  box-shadow:0 0 25px rgba(0,229,255,.28);overflow:hidden;}

.site-footer{margin:46px 0 8px;padding:14px 10px;text-align:center;font-size:.82rem;line-height:1.7;color:#cfc4ff;
  border-top:1px solid rgba(0,229,255,.35);background:linear-gradient(90deg,transparent,rgba(123,47,247,.18),transparent);}
.rev-card{padding:12px 16px;border-radius:14px;margin:8px 0;background:rgba(255,255,255,.06);border:1px solid rgba(0,229,255,.25);}
.rev-card .who{font-weight:600;color:#fff;} .rev-card .meta{color:#b9aee8;font-size:.78rem;}

/* ---------- dark inputs, dropdown menus and placeholders (readable text everywhere) ---------- */
[data-baseweb="select"] div,
[data-baseweb="base-input"] input,
.stTextInput input,
.stNumberInput input,
.stTextArea textarea{background-color:#121629 !important;color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
[data-baseweb="popover"],[data-baseweb="menu"],ul[role="listbox"]{background-color:#121629 !important;color:#ffffff !important;}
[data-baseweb="menu"] li,div[role="option"]{background-color:#121629 !important;color:#ffffff !important;}
[data-baseweb="menu"] li:hover,div[role="option"]:hover,div[role="option"] [aria-selected="true"]{
  background-color:#2b335c !important;color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
input::placeholder,textarea::placeholder{color:#94a3b8 !important;-webkit-text-fill-color:#94a3b8 !important;}

/* ================= CONTRAST RULE (last, so it wins): every box = dark background + white text ================= */
.stApp input:not([type="checkbox"]):not([type="radio"]):not([type="file"]):not([type="range"]):not([type="color"]),
.stApp textarea,.stApp [contenteditable="true"]{
  background-color:#121629 !important;color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;caret-color:#00e5ff !important;}
.stApp input::placeholder,.stApp textarea::placeholder{color:#94a3b8 !important;-webkit-text-fill-color:#94a3b8 !important;opacity:1 !important;}
.stApp input:-webkit-autofill,.stApp input:-webkit-autofill:focus{
  -webkit-text-fill-color:#ffffff !important;-webkit-box-shadow:0 0 0 1000px #121629 inset !important;caret-color:#ffffff;}
.stApp [data-baseweb="input"],.stApp [data-baseweb="base-input"],.stApp [data-baseweb="textarea"],
.stApp [data-baseweb="select"]>div{background-color:#121629 !important;}
.stApp [data-baseweb="select"] *,.stApp [role="combobox"],.stApp [role="combobox"] *{color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
.stApp [data-baseweb="select"] div{background-color:#121629 !important;}
.stApp [data-baseweb="select"] [data-baseweb="tag"],.stApp [data-baseweb="select"] [data-baseweb="tag"] div{background-color:#7b2ff7 !important;}
.stApp [data-baseweb="select"] svg{fill:#ffffff !important;}
/* drop-down lists and calendars open in a layer outside .stApp, so they need their own rules */
[data-baseweb="popover"] [data-baseweb="menu"],[data-baseweb="popover"] ul,[role="listbox"]{background-color:#121629 !important;}
[data-baseweb="menu"] li,[data-baseweb="menu"] li *,[role="option"],[role="option"] *{color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
[data-baseweb="menu"] li:hover,[role="option"]:hover,[role="option"][aria-selected="true"]{background-color:#2b335c !important;}
[data-baseweb="calendar"]{background-color:#121629 !important;}
[data-baseweb="calendar"] *{color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
[data-baseweb="calendar"] [aria-selected="true"],[data-baseweb="calendar"] [aria-selected="true"] *{background-color:#7b2ff7 !important;}

/* ---- newer Streamlit (react-aria widgets): same dark-box / white-text rule ---- */
.stApp :is([data-testid="stSelectbox"],[data-testid="stMultiSelect"],[data-testid="stTextInput"],[data-testid="stTextArea"],
  [data-testid="stNumberInput"],[data-testid="stDateInput"],[data-testid="stTimeInput"]) :is([role="group"],.react-aria-ComboBox,.react-aria-Group){
  background-color:#121629 !important;}
.stApp :is([data-testid="stSelectbox"],[data-testid="stMultiSelect"],[data-testid="stDateInput"],[data-testid="stTimeInput"]) button{
  background-color:#121629 !important;color:#ffffff !important;box-shadow:none !important;}
.stApp :is([data-testid="stSelectbox"],[data-testid="stMultiSelect"],[data-testid="stDateInput"],[data-testid="stTimeInput"]) :is(input,span,div,svg){
  color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
.stApp :is([data-testid="stSelectbox"],[data-testid="stMultiSelect"]) svg{fill:#ffffff !important;}
.stApp :is([data-testid="stNumberInput"]) button{background-color:#2a1260 !important;color:#ffffff !important;}
[data-rac][role="dialog"],.react-aria-Popover,.react-aria-ListBox,[role="grid"]{background-color:#121629 !important;color:#ffffff !important;}
.react-aria-Popover *,[role="grid"] *,[data-rac][role="dialog"] *{color:#ffffff !important;-webkit-text-fill-color:#ffffff !important;}
[role="gridcell"] [data-selected="true"],[role="gridcell"][aria-selected="true"],[role="gridcell"] [aria-selected="true"]{background-color:#7b2ff7 !important;}

.stApp [data-testid="stDateInput"]>div,.stApp [data-testid="stDateInput"]>div div,.stApp [data-testid="stDateInput"]>div button,
.stApp [data-testid="stTimeInput"]>div,.stApp [data-testid="stTimeInput"]>div div{background-color:#121629 !important;}
.stApp [data-testid="stMultiSelect"] [data-tag] button{background-color:transparent !important;}
</style>
"""

THREE_HERO = """
<div id="wrap" style="width:100%;height:100%;position:relative;font-family:sans-serif;">
  <canvas id="c" style="width:100%;height:100%;display:block;"></canvas>
  <div style="position:absolute;left:0;right:0;bottom:8px;text-align:center;color:#fff;
       font-size:13px;letter-spacing:4px;text-shadow:0 0 12px #00e5ff;">
       MOVE YOUR MOUSE · EXPLORE THE BRIDGE
  </div>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/three.js/r128/three.min.js"></script>
<script>
const canvas=document.getElementById('c');
const renderer=new THREE.WebGLRenderer({canvas,alpha:true,antialias:true});
renderer.setPixelRatio(Math.min(window.devicePixelRatio,2));
const scene=new THREE.Scene();
const camera=new THREE.PerspectiveCamera(55,2,0.1,100);camera.position.z=7;

const knot=new THREE.Mesh(new THREE.TorusKnotGeometry(1.3,0.4,180,24),
  new THREE.MeshStandardMaterial({color:0xff2e97,metalness:.7,roughness:.2,emissive:0x330022}));
scene.add(knot);
const wire=new THREE.Mesh(new THREE.IcosahedronGeometry(2.6,1),
  new THREE.MeshBasicMaterial({color:0x00e5ff,wireframe:true,transparent:true,opacity:.35}));
scene.add(wire);
const ring=new THREE.Mesh(new THREE.TorusGeometry(3.4,0.03,16,120),
  new THREE.MeshBasicMaterial({color:0xffd400}));
ring.rotation.x=Math.PI/2.4;scene.add(ring);
const ring2=ring.clone();ring2.material=new THREE.MeshBasicMaterial({color:0x7b2ff7});
ring2.rotation.x=-Math.PI/3;ring2.rotation.y=.6;scene.add(ring2);

// orbiting colourful spheres
const orbs=[];const cols=[0x00ff9d,0xffd400,0x00e5ff,0xff2e97,0x7b2ff7];
cols.forEach((c,i)=>{
  const m=new THREE.Mesh(new THREE.SphereGeometry(.22,24,24),
    new THREE.MeshStandardMaterial({color:c,emissive:c,emissiveIntensity:.6}));
  m.userData={r:3+i*.25,s:.6+i*.15,o:i*1.3};scene.add(m);orbs.push(m);
});

// particles
const N=900,pos=new Float32Array(N*3),col=new Float32Array(N*3);
for(let i=0;i<N;i++){
  pos[i*3]=(Math.random()-.5)*26;pos[i*3+1]=(Math.random()-.5)*14;pos[i*3+2]=(Math.random()-.5)*14;
  const k=new THREE.Color().setHSL(Math.random(),1,.6);col.set([k.r,k.g,k.b],i*3);
}
const g=new THREE.BufferGeometry();
g.setAttribute('position',new THREE.BufferAttribute(pos,3));
g.setAttribute('color',new THREE.BufferAttribute(col,3));
const pts=new THREE.Points(g,new THREE.PointsMaterial({size:.07,vertexColors:true}));
scene.add(pts);

scene.add(new THREE.AmbientLight(0xffffff,.5));
const l1=new THREE.PointLight(0x00e5ff,2,30);l1.position.set(5,4,5);scene.add(l1);
const l2=new THREE.PointLight(0xff2e97,2,30);l2.position.set(-5,-3,4);scene.add(l2);

let mx=0,my=0;
window.addEventListener('mousemove',e=>{mx=(e.clientX/innerWidth-.5)*2;my=(e.clientY/innerHeight-.5)*2;});
function resize(){const w=canvas.clientWidth,h=canvas.clientHeight;renderer.setSize(w,h,false);
  camera.aspect=w/h;camera.updateProjectionMatrix();}
window.addEventListener('resize',resize);resize();

const clock=new THREE.Clock();
(function loop(){
  const t=clock.getElapsedTime();
  knot.rotation.x=t*.5+my*.6;knot.rotation.y=t*.7+mx*.8;
  const s=1+Math.sin(t*2)*.05;knot.scale.set(s,s,s);
  wire.rotation.y=-t*.25;wire.rotation.x=t*.15;
  ring.rotation.z=t*.6;ring2.rotation.z=-t*.4;
  orbs.forEach(o=>{const d=o.userData;o.position.set(Math.cos(t*d.s+d.o)*d.r,Math.sin(t*d.s*1.3+d.o)*1.6,Math.sin(t*d.s+d.o)*d.r);});
  pts.rotation.y=t*.03;
  camera.position.x+=(mx*1.5-camera.position.x)*.05;
  camera.position.y+=(-my*1-camera.position.y)*.05;camera.lookAt(0,0,0);
  l1.color.setHSL((t*.05)%1,1,.6);
  renderer.render(scene,camera);requestAnimationFrame(loop);
})();
</script>
"""


# ======================================================================
# VIEWS/HOME — Landing page: department selection.
# ======================================================================
def _enter():
    choice = st.session_state.get(f"dept_choice_{lang()}")
    if choice != st.session_state.get("dept"):
        for k in ("stu_step", "stu_draft", "stu_primed", "stu_result"):
            st.session_state.pop(k, None)
    st.session_state["dept"] = choice
    goto(P_TAKE)


def render_home():
    render_hero(320)
    st.title(tr("🎓 Departmental Repository, Assessment & Grading Portal"))
    st.markdown(f"**{tr(INSTITUTION_NAME)}**")
    st.caption(tr(INSTITUTION_ADDRESS))
    st.caption(tr("Use the menu on the left (☰ on phones) to switch language."))
    st.markdown("---")

    st.markdown(tr("<div class='dept-card'><h3 style='margin:0'>🏛️ Select Your Department</h3>"
                "<div style='margin-top:6px'>Pick the department whose assessments and resources you need.</div></div>"),
                unsafe_allow_html=True)
    current = st.session_state.get("dept")
    idx = DEPARTMENTS.index(current) if current in DEPARTMENTS else None
    st.selectbox(
        tr("Choose the academic department whose resources you want to access"),
        DEPARTMENTS, index=idx, placeholder=tr("Select a department…"), key=f"dept_choice_{lang()}", format_func=dname,
    )

    chosen = st.session_state.get(f"dept_choice_{lang()}")
    st.button(tr("🚀 Enter Student Portal"), type="primary", disabled=not chosen,
              on_click=_enter, **STRETCH)

    c1, c2, c3 = st.columns(3)
    c1.markdown(tr("##### 🎓 Students\nTake assessments, review and edit answers, then download your report card."))
    c2.markdown(tr("##### 👨‍🏫 Faculty\nSign in from the sidebar to create questions, evaluate and view analytics."))
    c3.markdown(tr("##### 🛡️ Administrators\nManage departmental faculty credentials and monitor all departments."))
    if current_user() is None:
        st.info(tr("🔐 Faculty and administrators: open **Faculty Login** from the sidebar. "
                "Teacher pages are never shown to students."))


# ======================================================================
# VIEWS/LOGIN — Faculty / administrator sign-in.
# ======================================================================
def render_login(dept):
    banner(tr("🔐 Faculty Sign-In"), tr("Department-scoped credentials issued by the administrator"))
    if dept:
        st.markdown(trf("Signing in to: **{0}**", dept))
    else:
        st.warning(tr("Select your department on the **Home** page first (administrators may sign in directly)."))
    with st.form("login_form", clear_on_submit=False):
        username = st.text_input(tr("Username"), autocomplete="username")
        password = st.text_input(tr("Password"), type="password", autocomplete="current-password")
        go = st.form_submit_button(tr("🔓 Sign In"), **STRETCH)
    if go:
        ok, msg = login(username, password, dept)
        if ok:
            user = st.session_state["auth"]
            if user["must_change"]:
                st.session_state["flash"] = "🔑 Please set a new password to continue."
                goto(P_ACCOUNT)
            else:
                goto(P_ADMIN if user["role"] == "admin" else P_CREATOR)
            st.rerun()
        else:
            st.error(tr(msg))
    st.caption(tr("After 5 failed attempts the account is locked for 5 minutes. Sessions expire after 30 idle minutes."))


# ======================================================================
# VIEWS/ACCOUNT — Password change + sign-out for the logged-in teacher/admin.
# ======================================================================
def render_account(user):
    banner(tr("⚙️ My Account"), trf("Signed in as **{0}** · role: {1}", user['username'], user['role']))
    if "pw_ok" in st.session_state:
        st.success(tr(st.session_state.pop("pw_ok")))
    if user.get("must_change"):
        st.warning(tr("You are using a temporary password. Set a new one to unlock the dashboards."))
    with st.form("pw_form", clear_on_submit=True):
        old = st.text_input(tr("Current password"), type="password")
        new = st.text_input(trf("New password (min {0} chars, letters + digits)", MIN_PASSWORD_LEN), type="password")
        new2 = st.text_input(tr("Repeat new password"), type="password")
        go = st.form_submit_button(tr("🔑 Change Password"), **STRETCH)
    if go:
        if new != new2:
            st.error(tr("The new passwords do not match."))
        else:
            err = change_password(user, old, new)
            if err:
                st.error(tr(err))
            else:
                st.session_state["pw_ok"] = "✅ Password updated. Use the NEW password the next time you sign in."
                st.rerun()
    st.markdown("---")
    if st.button(tr("🚪 Sign Out"), **STRETCH):
        logout()
        goto(P_HOME)
        st.rerun()


# ======================================================================
# VIEWS/ADMIN — Administrator console: teacher credentials per department, audit log.
# ======================================================================
def render_admin(user):
    banner(tr("🛡️ Administrator Console"), tr("Manage departmental faculty credentials"))
    t_accounts, t_audit, t_storage = st.tabs([tr("👥 Faculty Accounts"), tr("🧾 Audit Log"), tr("🗄️ Storage & Backup")])

    with t_accounts:
        dept = st.selectbox(tr("Department"), DEPARTMENTS, key=f"adm_dept_{lang()}", format_func=dname)
        teachers = list_teachers(dept)
        st.markdown(trf("**Faculty accounts in {0}:** {1}", dept, ", ".join(f"`{t}`" for t in teachers) or tr("none yet")))

        st.markdown(tr("#### ➕ Create faculty account"))
        with st.form(f"add_t_{dept}", clear_on_submit=True):
            u = st.text_input(tr("Username"))
            p = st.text_input(tr("Temporary password"), type="password",
                              help=tr("The teacher must change it at first login."))
            if st.form_submit_button(tr("Create account"), **STRETCH):
                err = add_teacher(dept, u, p)
                st.error(tr(err)) if err else st.success(trf("Created `{0}`.", u.strip().lower()))
                if not err:
                    st.rerun()

        if teachers:
            st.markdown(tr("#### 🔄 Reset password / remove"))
            who = st.selectbox(tr("Account"), teachers, key=f"adm_who_{dept}")
            with st.form(f"reset_{dept}_{who}", clear_on_submit=True):
                newp = st.text_input(tr("New temporary password"), type="password")
                c1, c2 = st.columns(2)
                reset = c1.form_submit_button(tr("Reset password"), **STRETCH)
                remove = c2.form_submit_button(tr("🗑️ Delete account"), **STRETCH)
            if reset:
                err = reset_teacher_password(dept, who, newp)
                st.error(tr(err)) if err else st.success(tr("Password reset; teacher must change it at next login."))
            if remove:
                delete_teacher(dept, who)
                st.rerun()

    with t_audit:
        st.caption(tr("Most recent security events first (logins, failures, lockouts, password changes, finalised evaluations)."))
        lines = read_audit(80)
        st.code("\n".join(lines) if lines else "No events yet.", language="text")

    with t_storage:
        be = backend()
        st.caption(f"Streamlit {st.__version__} · Python {platform.python_version()}")
        if be.persistent:
            st.success(trf("Storage backend: **{0}** — data survives restarts.", be.name))
        else:
            st.warning(tr("Storage backend: **local disk**. On Streamlit Cloud this is erased whenever the app restarts. "
                       "Add SUPABASE_URL and SUPABASE_SERVICE_KEY to Secrets to make data permanent."))
        if st.button(tr("🔌 Test / initialise storage connection"), **STRETCH):
            try:
                ok, msg = be.check()
            except StorageError as e:
                ok, msg = False, str(e)
            (st.success if ok else st.error)(msg)
        with st.expander(tr("One-time Supabase setup SQL (SQL Editor → New query → Run)")):
            st.code(SETUP_SQL, language="sql")
        st.markdown(tr("##### 💾 Backup"))
        st.caption(tr("Exports all records (accounts, questions, submissions, marks, audit log) as one JSON file. "
                   "Uploaded files and report PDFs are not included — keep that file somewhere safe and export regularly."))
        if st.button(tr("Prepare backup file"), **STRETCH):
            st.session_state["backup_blob"] = json.dumps(be.all_docs(), indent=2, ensure_ascii=False).encode("utf-8")
        if "backup_blob" in st.session_state:
            st.download_button(tr("📥 Download backup (JSON)"), st.session_state["backup_blob"],
                               file_name=f"portal_backup_{datetime.now():%Y%m%d_%H%M}.json", mime="application/json", **STRETCH)

        st.markdown("---")
        st.markdown(tr("##### 🛟 Automatic backups & restore"))
        st.caption(trf("A backup is made automatically when someone uses the app and the newest one is older than {0} hours. "
                       "The latest {1} are kept. Backups contain all records (not uploaded files).",
                       BACKUP_EVERY_HOURS, KEEP_BACKUPS))
        try:
            backups = list_backups()
        except StorageError as e:
            backups = []
            st.error(str(e))
        if backups:
            st.markdown(trf("Latest backup: **{0}** ({1})", backups[0][1].strftime("%Y-%m-%d %H:%M"), backups[0][2]))
        if st.button(tr("💾 Back up now"), **STRETCH):
            create_backup("manual")
            st.success(tr("Backup created."))
            st.rerun()
        if backups:
            by_key = {k: (dt, kind) for k, dt, kind in backups}
            sel = st.selectbox(tr("Select a backup"), list(by_key), key="bk_sel",
                               format_func=lambda k: f"{by_key[k][0]:%Y-%m-%d %H:%M} · {by_key[k][1]}")
            st.download_button(tr("📥 Download this backup (JSON)"),
                               json.dumps(be.get(sel, {}), ensure_ascii=False).encode("utf-8"),
                               file_name=sel.split("/")[-1] + ".json", mime="application/json", **STRETCH)
            st.warning(tr("Restoring REPLACES all current records (accounts, questions, tests, submissions…) with the backup. "
                          "A safety copy of the current data is made first."))
            word = st.text_input(tr("Type RESTORE to confirm"), key="bk_word")
            if st.button(tr("♻️ Restore this backup"), **STRETCH):
                if word.strip() == "RESTORE":
                    n = restore_backup(sel)
                    audit("backup_restored", user["username"], sel)
                    st.success(trf("Restored {0} records.", n))
                else:
                    st.error(tr("Type RESTORE (capital letters) to confirm."))


# ======================================================================
# VIEWS/STUDENT — Student side: pick a test -> answer (timed) -> review/edit -> final submit; roster login; My Results.
# ======================================================================
MAX_BYTES = MAX_UPLOAD_MB * 1024 * 1024
SLOTS = {"doc": "w_up_{qid}", "code_file": "w_pyup_{qid}"}
_FLOW_KEYS = ("stu_step", "stu_draft", "stu_primed", "stu_result", "stu_test", "stu_started", "stu_seed")

_TIMER_HTML = """<div id="t" style="font-family:Orbitron,monospace,sans-serif;font-size:26px;color:#fff;text-align:center;
padding:8px;border-radius:14px;background:linear-gradient(120deg,rgba(255,46,151,.35),rgba(123,47,247,.35));
border:1px solid rgba(255,255,255,.3)">⏱️ <span id="s"></span></div>
<script>let r=__SEC__;const s=document.getElementById('s'),t=document.getElementById('t');
function f(){const h=Math.floor(r/3600),m=Math.floor(r%3600/60),x=r%60;
s.textContent=(h?String(h).padStart(2,'0')+':':'')+String(m).padStart(2,'0')+':'+String(x).padStart(2,'0');
if(r<=60)t.style.boxShadow='0 0 25px #ff2e97';if(r<=0){s.textContent='00:00';return}r--;setTimeout(f,1000)}f();</script>"""

if hasattr(st, "fragment"):
    @st.fragment(run_every=10)
    def _expiry_watch(deadline):
        """Every 10 s: when the time is up, rerun the whole app so the answers get auto-submitted."""
        if now() > deadline:
            st.rerun()
else:
    def _expiry_watch(deadline):
        return None


# ------------------------------------------------------------------ state helpers
def _init():
    ss.setdefault("stu_step", "pick")             # pick | answer | review | done
    ss.setdefault("stu_draft", {"name": "", "roll": "", "answers": {}})
    ss.setdefault("stu_primed", False)


def _reset():
    for k in list(ss.keys()):
        if k.startswith("w_") or k in _FLOW_KEYS:
            del ss[k]
    _init()


def _slots_for(q):
    return {"mcq": [], "short": ["doc"], "long": ["doc"], "code": ["code_file", "doc"]}[q["type"]]


def _prime(questions):
    """Copy the saved draft back into widget state when (re)entering the answer step."""
    if ss["stu_primed"]:
        return
    d = ss["stu_draft"]
    for q in questions:
        qid, a = q["id"], d["answers"].get(str(q["id"]), {})
        if q["type"] == "mcq":
            if a.get("choice") in q["options"]:
                ss[f"w_choice_{qid}"] = a["choice"]
            else:
                ss.pop(f"w_choice_{qid}", None)
        elif q["type"] == "code":
            ss[f"w_code_{qid}"] = a.get("code", "")
        else:
            ss[f"w_text_{qid}"] = a.get("text", "")
        for slot in SLOTS:
            ss[f"w_rm_{qid}_{slot}"] = False
    ss["stu_primed"] = True


def _collect(questions):
    """Read every widget into the draft. Returns a list of problems."""
    d, problems = ss["stu_draft"], []
    answers = {}
    for q in questions:
        qid = q["id"]
        prev = d["answers"].get(str(qid), {})
        a = {"choice": None, "text": "", "code": "", "files": {}}
        if q["type"] == "mcq":
            a["choice"] = ss.get(f"w_choice_{qid}")
        elif q["type"] == "code":
            a["code"] = ss.get(f"w_code_{qid}", "")
        else:
            a["text"] = ss.get(f"w_text_{qid}", "")
        for slot in _slots_for(q):
            up = ss.get(SLOTS[slot].format(qid=qid))
            if up is not None:
                if up.size > MAX_BYTES:
                    problems.append(f"Q{q['number']}: '{up.name}' is larger than {MAX_UPLOAD_MB} MB and was ignored.")
                else:
                    a["files"][slot] = {"name": up.name, "bytes": up.getvalue()}
            elif slot in prev.get("files", {}) and not ss.get(f"w_rm_{qid}_{slot}"):
                a["files"][slot] = prev["files"][slot]
        answers[str(qid)] = a
    d["answers"] = answers
    return problems


def _is_answered(q, a):
    if q["type"] == "mcq":
        return bool(a.get("choice"))
    return bool(a.get("text", "").strip() or a.get("code", "").strip() or a.get("files"))


def _identity(store):
    """(name, roll) of whoever is taking the test: the signed-in roster student, or what was typed."""
    s = current_student(store.dept)
    d = ss["stu_draft"]
    return (s["name"], s["roll"]) if s else (d["name"], d["roll"])


# ------------------------------------------------------------------ roster login
def _render_login(store):
    banner(tr("🎓 Student Login"), trf("Department of {0} — sign in with your roll number and PIN", store.dept))
    st.info(tr("Your class teacher gives you a roll number and a 6-digit PIN. Ask them if you have forgotten the PIN."))
    with st.form("student_login"):
        roll = st.text_input(tr("Roll Number"))
        pin = st.text_input(tr("PIN"), type="password", max_chars=6)
        go = st.form_submit_button(tr("🔓 Login"), **STRETCH)
    if go:
        ok, msg = student_login(store.dept, roll, pin)
        if ok:
            st.rerun()
        else:
            st.error(tr(msg))


# ------------------------------------------------------------------ tests available to students
def _available_tests(store, questions):
    tests = sorted([t for t in store.tests() if t.get("published")], key=lambda t: t.get("open_at") or t["created_at"])
    if not tests and questions:    # departments that have not created tests yet: one general test with all questions
        tests = [{"id": "ALL", "title": "General Assessment", "instructions": "", "question_ids": [q["id"] for q in questions],
                  "open_at": "", "close_at": "", "duration_min": 0, "shuffle_questions": False,
                  "shuffle_options": False, "published": True, "created_at": ""}]
    return tests


def _window_text(t):
    o, c = t.get("open_at"), t.get("close_at")
    parts = []
    if o:
        parts.append(trf("Opens: {0}", o[:16]))
    if c:
        parts.append(trf("Closes: {0}", c[:16]))
    return " · ".join(parts)


def _render_pick(store):
    banner(tr("📝 Take Assessment"), trf("Department of {0} — choose a test to begin", store.dept))
    questions = store.questions()
    tests = _available_tests(store, questions)
    if not tests:
        st.warning(tr("No tests have been published for this department yet. Please check back later."))
        return
    student = current_student(store.dept)
    if student:
        name, roll = student["name"], student["roll"]
        st.success(trf("Signed in as **{0}** (Roll {1})", name, roll))
    else:
        c1, c2 = st.columns(2)
        name = c1.text_input(tr("Student Name"), placeholder=tr("e.g. Rahul Sharma"), key="anon_name").strip()
        roll = c2.text_input(tr("Roll Number"), placeholder=tr("e.g. 102"), key="anon_roll").strip()
    submitted = {(s.get("test_id"), norm_roll(s["roll_no"])) for s in store.submissions()}
    at = now()
    by_id = {q["id"]: q for q in questions}
    for t in tests:
        status = test_status(t, at)
        total = sum(by_id[i]["max_marks"] for i in t["question_ids"] if i in by_id)
        icon = {"open": "🟢", "scheduled": "🕒", "closed": "🔒"}[status]
        with st.expander(f"{icon} {tr(t['title'])}", expanded=True):
            if t.get("instructions"):
                st.info(t["instructions"])
            meta = [trf("{0} question(s)", len(t["question_ids"])), trf("Total marks: {0:.1f}", total)]
            if t.get("duration_min"):
                meta.append(trf("Time limit: {0} min", t["duration_min"]))
            st.caption(" · ".join(meta))
            if _window_text(t):
                st.caption("🗓️ " + _window_text(t))
            already = bool(roll) and (t["id"], norm_roll(roll)) in submitted
            resume = bool(student and store.get_attempt(t["id"], student["roll"]))
            if already:
                st.success(tr("✅ You have already submitted this test."))
            elif status == "scheduled":
                st.info(tr("🕒 This test has not opened yet."))
            elif status == "closed":
                st.warning(tr("🔒 This test is closed."))
            elif st.button(tr("▶️ Resume test") if resume else tr("▶️ Start test"), key=f"start_{t['id']}", type="primary", **STRETCH):
                if not name or not roll:
                    st.error(tr("Please enter both your name and roll number."))
                else:
                    _start(store, t, student, name, roll)


def _start(store, t, student, name, roll):
    if student:
        started = parse_dt(store.start_attempt(t["id"], student["roll"])["started_at"])
        seed = f"{t['id']}-{student['key']}"
    else:
        started = now()
        seed = f"{t['id']}-{secrets.token_hex(4)}"
    deadline = attempt_deadline(t, started)
    if deadline and now() > deadline + timedelta(seconds=LATE_GRACE_SECONDS):
        st.error(tr("⏰ Your time for this test is over."))
        return
    _reset()
    ss.update(stu_test=t["id"], stu_started=started.strftime("%Y-%m-%d %H:%M:%S"), stu_seed=seed, stu_step="answer",
              stu_primed=False, stu_draft={"name": name, "roll": roll, "answers": {}})
    st.rerun()


def _test_context(store):
    """(test, questions in the order this student sees them, deadline) for the running attempt."""
    questions = store.questions()
    t = next((x for x in _available_tests(store, questions) if x["id"] == ss.get("stu_test")), None)
    if t is None:
        _reset()
        st.rerun()
    ids = set(t["question_ids"])
    qs = [dict(q) for q in questions if q["id"] in ids]
    seed = ss["stu_seed"]
    if t.get("shuffle_questions"):
        random.Random(seed).shuffle(qs)
    if t.get("shuffle_options"):
        for q in qs:
            if q["type"] == "mcq":
                opts = list(q["options"])
                random.Random(f"{seed}-{q['id']}").shuffle(opts)
                q["options"] = opts
    deadline = attempt_deadline(t, parse_dt(ss["stu_started"]))
    return t, qs, deadline


def _timer(deadline):
    if not deadline:
        return
    remaining = max(0, int((deadline - now()).total_seconds()))
    render_html(_TIMER_HTML.replace("__SEC__", str(remaining)), height=64)
    _expiry_watch(deadline)


# ------------------------------------------------------------------ step 1: answer
@st.cache_data(max_entries=80, ttl=900, show_spinner=False)
def _qimage_bytes(dept, rel):
    return DeptStore(dept).read_qimage(rel)


def show_question_image(store, q):
    """The picture of a question (formulas / diagrams), if it has one."""
    if q.get("image"):
        data = _qimage_bytes(store.dept, q["image"])
        if data:
            st.image(data)


def _question_header(store, q):
    tag = f" · _{q['identifier']}_" if q.get("identifier") else ""
    st.markdown(trf("#### Q{0}. {1}", q['number'], q['question']))
    show_question_image(store, q)
    st.caption(trf("{0:.1f} mark(s) · {1}{2}", q['max_marks'], QUESTION_TYPES.get(q['type'], q['type']), tag))


def _file_slot(q, slot, label, types):
    qid = q["id"]
    existing = ss["stu_draft"]["answers"].get(str(qid), {}).get("files", {}).get(slot)
    if existing:
        c1, c2 = st.columns([3, 1])
        c1.caption(trf("📎 Attached: **{0}** ({1:.1f} KB) — upload below to replace", existing['name'], len(existing['bytes']) / 1024))
        c2.checkbox(tr("Remove"), key=f"w_rm_{qid}_{slot}")
    st.file_uploader(tr(label), type=types, key=SLOTS[slot].format(qid=qid))


def _render_answer(store, t, questions, deadline):
    _prime(questions)
    banner(tr(t["title"]), trf("Department of {0} — answer, review, modify, then submit", store.dept))
    _timer(deadline)
    name, roll = _identity(store)
    st.caption(trf("**Name:** {0}  ·  **Roll No.:** {1}", name, roll))
    st.info(tr("💡 Nothing is final yet. After answering you will get a **review screen** where you can still "
            "edit answers and replace uploaded files before the final submission."))
    st.markdown("---")

    for q in questions:
        qid = q["id"]
        _question_header(store, q)
        if q["type"] == "mcq":
            st.radio(tr("Choose"), q["options"], index=None, key=f"w_choice_{qid}", label_visibility="collapsed")
        elif q["type"] == "short":
            st.text_input(tr("Answer"), placeholder=tr("Type a concise answer…"), key=f"w_text_{qid}", label_visibility="collapsed")
            _file_slot(q, "doc", "📄 Upload handwritten answer (PDF / PNG / JPG) — optional", DOC_EXTS)
        elif q["type"] == "long":
            st.text_area(tr("Answer"), placeholder=tr("Write the detailed answer / derivation…"), height=180,
                         key=f"w_text_{qid}", label_visibility="collapsed")
            _file_slot(q, "doc", "📄 Upload handwritten answer script (PDF / PNG / JPG) — optional", DOC_EXTS)
        else:  # code
            st.text_area(tr("Code"), placeholder=tr("# Paste or type your Python code here (it is stored, never executed)"),
                         height=220, key=f"w_code_{qid}", label_visibility="collapsed")
            _file_slot(q, "code_file", "🐍 Upload code file (.py / .txt editor output)", CODE_EXTS)
            _file_slot(q, "doc", "🖼️ Upload output screenshot / report (PDF / PNG / JPG) — optional", DOC_EXTS)
        st.markdown(tr("<br>"), unsafe_allow_html=True)

    if st.button(tr("👀 Review My Answers →"), type="primary", **STRETCH):
        for p in _collect(questions):
            st.warning(tr(p))
        ss["stu_step"], ss["stu_primed"] = "review", False
        st.rerun()


# ------------------------------------------------------------------ step 2: review
def _preview_files(a):
    for slot, f in a.get("files", {}).items():
        kind = "Code file" if slot == "code_file" else "Document / image"
        st.markdown(trf("📎 **{0}:** `{1}` ({2:.1f} KB)", kind, f['name'], len(f['bytes']) / 1024))
        name = f["name"].lower()
        if name.endswith((".png", ".jpg", ".jpeg")):
            try:
                st.image(f["bytes"], width=380)
            except Exception:  # corrupt / unreadable image
                st.warning(tr("Preview not available for this file (it will still be submitted)."))
        elif name.endswith((".py", ".txt")):
            st.code(f["bytes"].decode("utf-8", errors="replace")[:5000], language="python")


def _render_review(store, t, questions, deadline):
    d = ss["stu_draft"]
    banner(tr("🔍 Review Before Final Submission"), tr("Check everything. You can still go back and change any answer."))
    _timer(deadline)
    name, roll = _identity(store)
    st.markdown(trf("**Name:** {0}  ·  **Roll No.:** {1}  ·  **Department:** {2}", name, roll, store.dept))
    st.markdown("---")
    missing = []
    for q in questions:
        a = d["answers"].get(str(q["id"]), {})
        _question_header(store, q)
        if not _is_answered(q, a):
            missing.append(q["number"])
            st.error(tr("⚠️ Not answered"))
        elif q["type"] == "mcq":
            st.success(trf("Selected: **{0}**", a['choice']))
        else:
            if a.get("text", "").strip():
                st.info(tr(a["text"]))
            if a.get("code", "").strip():
                st.code(a["code"], language="python")
            _preview_files(a)
        st.markdown(tr("<br>"), unsafe_allow_html=True)

    if missing:
        st.warning(trf("Unanswered question(s): {0}. You may still submit, but unanswered questions get zero.",
                       ", ".join(f"Q{m}" for m in missing)))
    confirm = st.checkbox(tr("✅ I confirm these answers are my own work and I want to submit them."), key="w_confirm")

    c1, c2 = st.columns(2)
    if c1.button(tr("✏️ Edit My Answers"), **STRETCH):
        ss["stu_step"], ss["stu_primed"] = "answer", False
        st.rerun()
    if c2.button(tr("🚀 Final Submit"), type="primary", disabled=not confirm, **STRETCH):
        _final_submit(store, t, questions)


def _final_submit(store, t, questions, auto=False):
    d = ss["stu_draft"]
    student = current_student(store.dept)
    if store.has_roster() and not student:
        st.error(tr("Your login session expired. Please sign in again — your answers are still here."))
        return
    name, roll = _identity(store)
    if store.submission_for(t["id"], roll):
        st.error(tr("A submission already exists for this roll number in this test. Please contact your faculty if this is a mistake."))
        return
    deadline = attempt_deadline(t, parse_dt(ss["stu_started"]))
    late = bool(deadline and now() > deadline + timedelta(seconds=LATE_GRACE_SECONDS))
    pin = None if student else f"{secrets.randbelow(10 ** 6):06d}"
    paper = [{k: q.get(k, "") for k in ("id", "number", "identifier", "type", "question", "options", "answer", "max_marks", "image")}
             for q in sorted(questions, key=lambda q: natural_key(q["number"]))]
    marks, answers = {}, {}
    for q in questions:
        a = d["answers"].get(str(q["id"]), {"choice": None, "text": "", "code": "", "files": {}})
        answers[str(q["id"])] = {"choice": a["choice"], "text": a["text"], "code": a["code"], "files": {}}
        if q["type"] == "mcq":
            if not a["choice"]:
                marks[str(q["id"])] = 0.0
            else:                                   # right answer = full marks, wrong answer = 0
                marks[str(q["id"])] = q["max_marks"] if a["choice"] == q["answer"] else 0.0
    sid = store.add_submission({
        "department": store.dept, "student_name": name, "roll_no": roll, "timestamp": now_str(),
        "test_id": t["id"], "test_title": t["title"], "started_at": ss["stu_started"], "late": late, "auto_submitted": auto,
        "pin": hash_secret(pin, iterations=200_000) if pin else None, "paper": paper, "answers": answers,
        "marks": marks, "remarks": {}, "overall_feedback": "", "status": "submitted",
    })
    for q in questions:  # persist uploads only now, under sanitised unique names
        for slot, f in d["answers"].get(str(q["id"]), {}).get("files", {}).items():
            rel = store.save_upload(sid, q["id"], slot, f["name"], f["bytes"])
            answers[str(q["id"])]["files"][slot] = {"name": f["name"], "path": rel}
    store.update_submission(sid, {"answers": answers})
    mcq_total = sum(q["max_marks"] for q in questions if q["type"] == "mcq")
    ss["stu_result"] = {"id": sid, "pin": pin, "name": name, "mcq_got": max(0.0, sum(marks.values())),
                        "mcq_total": mcq_total, "celebrated": False, "late": late, "auto": auto, "test": t["title"]}
    ss["stu_step"] = "done"
    ss["stu_primed"] = False
    st.rerun()


# ------------------------------------------------------------------ step 3: done
def _render_done():
    r = ss["stu_result"]
    st.success(trf("🎉 Assessment submitted successfully, {0}!", r['name']))
    if r.get("auto"):
        st.warning(tr("⏰ Time was up, so your answers were submitted automatically."))
    if r.get("late"):
        st.warning(tr("⚠️ This submission arrived after the deadline and has been marked as late."))
    if not r["celebrated"]:
        st.balloons()
        r["celebrated"] = True
    st.markdown(trf("### Submission ID: `{0}`", r['id']))
    if r["pin"]:
        st.markdown(trf("<div class='pin-card'>YOUR PRIVATE ACCESS PIN<div class='pin'>{0}</div><div>Shown only once — you need <b>Submission ID + PIN</b> to download your report card.</div></div>", r['pin']),
                    unsafe_allow_html=True)
    else:
        st.info(tr("Your result will appear under **My Report Card** after your teacher finishes the evaluation."))
    if r["mcq_total"]:
        c1, c2 = st.columns(2)
        c1.metric(tr("MCQ marks (auto-graded)"), f"{r['mcq_got']:.1f} / {r['mcq_total']:.1f}")
        c2.metric(tr("Other answers"), tr("Awaiting faculty evaluation ⏳"))
    if r["pin"]:
        st.download_button(tr("📥 Download Submission Receipt"),
                           f"Submission ID: {r['id']}\nAccess PIN: {r['pin']}\nStudent: {r['name']}\n"
                           f"Keep this safe. Use both on the 'My Report Card' page once evaluation is finished.\n",
                           file_name=f"receipt_{r['id']}.txt", **STRETCH)
    if st.button(tr("🔄 Back to the test list"), **STRETCH):
        _reset()
        st.rerun()


# ------------------------------------------------------------------ entry points
def render_assessment(store):
    _init()
    if store.has_roster() and not current_student(store.dept):
        _render_login(store)
        return
    step = ss["stu_step"]
    if step == "done":
        _render_done()
    elif step in ("answer", "review"):
        t, questions, deadline = _test_context(store)
        if deadline and now() > deadline:              # time is up -> submit whatever the student has typed
            if step == "answer":
                _collect(questions)
            _final_submit(store, t, questions, auto=True)
            return
        if step == "review":
            _render_review(store, t, questions, deadline)
        else:
            _render_answer(store, t, questions, deadline)
    else:
        _render_pick(store)


def _show_report(store, sub):
    sid = sub["submission_id"]
    t = totals(sub)
    st.success(trf("Report card ready for **{0}** (Roll {1})", sub['student_name'], sub['roll_no']))
    if sub.get("test_title"):
        st.caption(trf("Assessment: {0}", sub["test_title"]))
    c1, c2, c3, c4 = st.columns(4)
    c1.metric(tr("Marks"), f"{t['obtained']:.1f} / {t['max']:.1f}")
    c2.metric(tr("Percentage"), f"{t['percent']:.1f}%")
    c3.metric(tr("Grade"), t["grade"])
    c4.metric(tr("Result"), tr("PASS ✅") if t["passed"] else tr("FAIL ❌"))
    try:
        data = store.load_report(sid) or build_report_pdf(sub, store.dept)
        st.download_button(tr("📄 Download Official Report Card (PDF)"), data,
                           file_name=f"ReportCard_{sid}.pdf", mime="application/pdf", key=f"pdf_{sid}", **STRETCH)
        st.download_button(tr("🖨️ Printable report card — English + বাংলা (HTML)"),
                           build_report_html(sub, store.dept).encode("utf-8"),
                           file_name=f"ReportCard_{sid}.html", mime="text/html", key=f"html_{sid}", **STRETCH)
        st.caption(tr("Use the HTML version if the name or remarks are in Bengali: open it, then Print → Save as PDF."))
    except ImportError:
        st.error(tr("PDF support (reportlab) is not installed on the server."))


def _render_my_results(store, student):
    banner(tr("🎓 My Report Card"), trf("{0} · Roll {1}", student["name"], student["roll"]))
    mine = [s for s in store.submissions() if norm_roll(s["roll_no"]) == student["key"]]
    if not mine:
        st.info(tr("You have not submitted any test yet."))
        return
    rows, done = [], []
    for s in sorted(mine, key=lambda s: s["timestamp"]):
        t = totals(s)
        fin = s["status"] == "finalized"
        rows.append({"Test": s.get("test_title") or "—", "Submitted": s["timestamp"][:16],
                     "Status": tr("Finalised") if fin else tr("Pending"),
                     "Marks": f"{t['obtained']:.1f} / {t['max']:.1f}" if fin else "—",
                     "Percent": round(t["percent"], 1) if fin else None, "Grade": t["grade"] if fin else "—"})
        if fin:
            done.append((s, t))
    show_df(pd.DataFrame(rows))
    if done:
        c1, c2, c3 = st.columns(3)
        c1.metric(tr("Tests evaluated"), len(done))
        c2.metric(tr("Average"), f"{sum(t['percent'] for _, t in done) / len(done):.1f}%")
        c3.metric(tr("Best score"), f"{max(t['percent'] for _, t in done):.1f}%")
        if len(done) >= 2:
            st.markdown(tr("**Your progress across tests (%)**"))
            st.line_chart(pd.DataFrame({"%": [t["percent"] for _, t in done]},
                                       index=[f"{i + 1}. {s.get('test_title') or '—'}" for i, (s, _) in enumerate(done)]),
                          color="#00e5ff")
        by_id = {s["submission_id"]: s for s, _ in done}
        pick = st.selectbox(tr("Choose a report card"), list(by_id), key=f"res_pick_{ss.get('lang', 'en')}",
                            format_func=lambda i: f"{by_id[i].get('test_title') or '—'} · {by_id[i]['timestamp'][:10]}")
        _show_report(store, by_id[pick])
    else:
        st.info(tr("⏳ Your answers are received, but the faculty has not finalised the evaluation yet."))


def render_report_card(store):
    student = current_student(store.dept)
    if store.has_roster():
        if not student:
            _render_login(store)
        else:
            _render_my_results(store, student)
        return
    banner(tr("🎓 My Report Card"), tr("Enter the Submission ID and PIN you received after submitting"))
    with st.form("card_lookup"):
        sid = st.text_input(tr("Submission ID"), placeholder=trf("e.g. {0}-0001", store.slug[:3].upper())).strip().upper()
        pin = st.text_input(tr("Access PIN"), type="password", max_chars=6)
        go = st.form_submit_button(tr("🔎 Find My Report Card"), **STRETCH)
    if go:
        key = f"pin:{store.slug}:{sid}"
        wait = lock_remaining(key)
        sub = store.get_submission(sid) if sid else None
        if wait:
            st.error(trf("Too many wrong PINs. Try again in {0} minute(s).", wait // 60 + 1))
        elif not sub or not sub.get("pin") or not verify_secret(pin, sub["pin"]):
            register_failure(key if sub else f"pin:{store.slug}:unknown")
            st.error(tr("Submission ID or PIN is incorrect."))
        else:
            clear_failures(key)
            ss["card_sid"] = sid
    sid = ss.get("card_sid")
    sub = store.get_submission(sid) if sid else None
    if sub:
        if sub["status"] != "finalized":
            st.info(tr("⏳ Your answers are received, but the faculty has not finalised the evaluation yet."))
        else:
            _show_report(store, sub)


# ======================================================================
# VIEWS/MATERIALS — Syllabus & study materials: students browse/download, teachers upload/manage (per-department folders).
# ======================================================================
def _fmt_size(n):
    return f"{n / 1024:.0f} KB" if n < 1024 * 1024 else f"{n / 1024 / 1024:.1f} MB"


def _sem_label(code):
    return tr("General") if code == "General" else trf("Semester {0}", code)


def _cat_label(code):
    return tr(MATERIAL_CATEGORIES.get(code, code))


@st.cache_data(max_entries=6, ttl=900, show_spinner=False)
def _material_bytes(dept, mid, stamp):
    return DeptStore(dept).read_material(mid)


# ------------------------------------------------------------------ preview (PDF pages, images, text, Word, PowerPoint)
@st.cache_data(max_entries=40, ttl=900, show_spinner=False)
def _pdf_page(dept, mid, stamp, page):
    """(PNG of one PDF page, total pages). `page` is 0-based. Drawn on the server, so it works in every browser."""
    data = _material_bytes(dept, mid, stamp)
    try:
        import pypdfium2 as pdfium
        pdf = pdfium.PdfDocument(data)
        n = len(pdf)
        img = pdf[min(page, n - 1)].render(scale=1.5).to_pil()
    except ImportError:                              # fall back to poppler (packages.txt) when pypdfium2 is missing
        from pdf2image import convert_from_bytes, pdfinfo_from_bytes
        n = int(pdfinfo_from_bytes(data)["Pages"])
        img = convert_from_bytes(data, dpi=110, first_page=page + 1, last_page=page + 1)[0]
    buf = io.BytesIO()
    img.convert("RGB").save(buf, format="PNG", optimize=True)
    return buf.getvalue(), n


@st.cache_data(max_entries=40, ttl=300, show_spinner=False)
def _material_link(dept, mid, stamp):
    return DeptStore(dept).material_link(mid)


MAX_SHOT_PAGES = 30


def _parse_pages(text, n):
    """'3' / '2-5' / '1,4,7-9' -> sorted page numbers inside 1..n (empty list if nothing valid)."""
    text = re.sub(r"\s*-\s*", "-", text.strip())
    pages = set()
    for part in re.split(r"[,;\s]+", text):
        m = re.fullmatch(r"(\d+)-(\d+)", part)
        if m:
            a, b = sorted((int(m.group(1)), int(m.group(2))))
            pages.update(range(a, b + 1))
        elif part.isdigit():
            pages.add(int(part))
    return sorted(p for p in pages if 1 <= p <= n)


def _render_pages(dept, mid, stamp, pages, scale, stem):
    """Selected PDF pages as pictures: one PNG, or a ZIP of PNGs. Returns (bytes, file name, mime type)."""
    data = _material_bytes(dept, mid, stamp)
    try:
        import pypdfium2 as pdfium
        pdf = pdfium.PdfDocument(data)
        images = [pdf[p - 1].render(scale=scale).to_pil().convert("RGB") for p in pages]
    except ImportError:
        from pdf2image import convert_from_bytes
        images = [convert_from_bytes(data, dpi=int(72 * scale), first_page=p, last_page=p)[0].convert("RGB") for p in pages]
    blobs = []
    for img in images:
        buf = io.BytesIO()
        img.save(buf, format="PNG", optimize=True)
        blobs.append(buf.getvalue())
    if len(blobs) == 1:
        return blobs[0], f"{stem}_page_{pages[0]}.png", "image/png"
    zbuf = io.BytesIO()
    with zipfile.ZipFile(zbuf, "w", zipfile.ZIP_STORED) as z:
        for p, blob in zip(pages, blobs):
            z.writestr(f"{stem}_page_{p:03d}.png", blob)
    return zbuf.getvalue(), f"{stem}_pages_{pages[0]}-{pages[-1]}.zip", "application/zip"


def _screenshot_tool(store, m, mid, n_pages, current_page):
    st.markdown(tr("##### 📸 Save pages as pictures (screenshots)"))
    c1, c2 = st.columns([3, 2])
    txt = c1.text_input(tr("Pages to capture (examples: 3 · 2-5 · 1,4,7)"), value=str(current_page), key=f"shot_pages_{mid}_{lang()}")
    quality = c2.radio(tr("Picture quality"), [2.0, 3.0], horizontal=True, key=f"shot_q_{mid}_{lang()}",
                       format_func=lambda s: tr("Standard") if s == 2.0 else tr("High (sharper, larger file)"))
    if st.button(tr("📸 Create screenshot"), key=f"shot_go_{mid}", **STRETCH):
        pages = _parse_pages(txt, n_pages)
        if not pages:
            st.error(trf("Please enter valid page numbers between 1 and {0}.", n_pages))
        elif len(pages) > MAX_SHOT_PAGES:
            st.error(trf("You can capture at most {0} pages at a time.", MAX_SHOT_PAGES))
        else:
            stem = re.sub(r"[^A-Za-z0-9_-]+", "_", m["title"]).strip("_")[:40] or "material"
            try:
                with st.spinner(tr("Creating the picture(s)…")):
                    blob, fname, mime = _render_pages(store.dept, mid, m["uploaded_at"], pages, quality, stem)
                ss[f"shot_{mid}"] = {"data": blob, "name": fname, "mime": mime, "n": len(pages)}
            except Exception:
                ss.pop(f"shot_{mid}", None)
                st.error(tr("Screenshot could not be created for this file."))
    out = ss.get(f"shot_{mid}")
    if out:
        st.success(trf("Ready: {0} page(s) captured.", out["n"]))
        st.download_button(tr("⬇️ Download picture (PNG)") if out["mime"] == "image/png" else tr("⬇️ Download pictures (ZIP)"),
                           out["data"], file_name=out["name"], mime=out["mime"], key=f"shot_dl_{mid}", **STRETCH)


def _office_text(data, kind):
    """Plain text of a .docx / .pptx (no pictures or layout). Returns '' when nothing can be read."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            if sum(i.file_size for i in z.infolist()) > 40 * 1024 * 1024:      # refuse zip bombs
                return ""
            if kind == "docx":
                ns = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
                root = ET.fromstring(z.read("word/document.xml"))
                paras = ["".join(t.text or "" for t in p.iter(ns + "t")) for p in root.iter(ns + "p")]
                return "\n\n".join(p for p in paras if p.strip())
            ns = "{http://schemas.openxmlformats.org/drawingml/2006/main}"
            names = sorted((n for n in z.namelist() if re.fullmatch(r"ppt/slides/slide\d+\.xml", n)),
                           key=lambda n: int(re.search(r"(\d+)", n.rsplit("/", 1)[-1]).group(1)))
            out = []
            for i, n in enumerate(names, 1):
                text = " ".join(t.text or "" for t in ET.fromstring(z.read(n)).iter(ns + "t")).strip()
                out.append(f"[{tr('Slide')} {i}]  {text}")
            return "\n\n".join(out)
    except Exception:
        return ""


def _preview(store, m, mid, data):
    name = m["filename"].lower()
    ext = name.rsplit(".", 1)[-1] if "." in name else ""
    if ext == "pdf":
        n, page = None, 1
        try:
            _, n = _pdf_page(store.dept, mid, m["uploaded_at"], 0)
            if n > 1:
                c1, c2 = st.columns([1, 3])
                page = c1.number_input(tr("Page"), 1, n, 1, key=f"pv_pg_{mid}_{lang()}")
                c2.markdown("<br>", unsafe_allow_html=True)
                c2.caption(trf("of {0} page(s)", n))
            png, _ = _pdf_page(store.dept, mid, m["uploaded_at"], int(page) - 1)
            st.image(png)
        except Exception:
            st.warning(tr("Preview not available for this PDF (it may be password-protected or damaged). Please download it."))
        link = _material_link(store.dept, mid, m["uploaded_at"])
        if link:
            st.link_button(tr("🔗 Open the full PDF in a new tab"), link)
        if n:
            _screenshot_tool(store, m, mid, n, int(page))
    elif ext in ("png", "jpg", "jpeg"):
        try:
            st.image(data, width=700)
        except Exception:
            st.warning(tr("Preview not available for this image."))
    elif ext in ("txt", "py", "csv", "json", "md"):
        st.code(data.decode("utf-8", errors="replace")[:20000], language="python" if ext == "py" else "text")
    elif ext in ("docx", "pptx"):
        text = _office_text(data, ext)
        if text:
            st.caption(tr("Showing the text only (pictures and formatting are not shown)."))
            st.code(text[:12000], language="text", wrap_lines=True)
        else:
            st.info(tr("Direct preview is not available for this file type."))
    else:
        st.info(tr("Direct preview is not available for this file type."))


# ------------------------------------------------------------------ students (and everyone): browse + download
def render_study_materials(store):
    banner(tr("📚 Study Materials & Syllabus"),
           trf("Department of {0} — pick a folder, choose a material and download", store.dept))
    mats = store.materials()
    if not mats:
        st.info(tr("No study materials have been uploaded for this department yet. Please check back later."))
        return

    c1, c2, c3 = st.columns([2, 1.4, 2])
    cat = c1.selectbox(tr("Folder"), ["all"] + list(MATERIAL_CATEGORIES), key=f"mat_cat_{lang()}",
                       format_func=lambda c: tr("All folders") if c == "all" else "📁 " + _cat_label(c))
    sem = c2.selectbox(tr("Semester"), ["all"] + SEMESTERS, key=f"mat_sem_{lang()}",
                       format_func=lambda c: tr("All semesters") if c == "all" else _sem_label(c))
    q = c3.text_input(tr("Search title or subject"), key="mat_q").strip().lower()

    shown = [m for m in mats
             if (cat == "all" or m["category"] == cat) and (sem == "all" or m["semester"] == sem)
             and (not q or q in m["title"].lower() or q in m.get("subject", "").lower())]
    st.caption(trf("{0} material(s) found", len(shown)))
    if not shown:
        st.warning(tr("Nothing matches your filters."))
        return

    show_df(pd.DataFrame([{
        "Title": m["title"], "Folder": _cat_label(m["category"]), "Subject / Paper": m.get("subject", ""),
        "Semester": _sem_label(m["semester"]), "Size": _fmt_size(m["size"]), "Uploaded": m["uploaded_at"][:10],
    } for m in shown]))

    by_id = {m["id"]: m for m in shown}
    mid = st.selectbox(tr("Choose a material to download"), list(by_id), key=f"mat_choice_{lang()}",
                       format_func=lambda i: f"{by_id[i]['title']}  ·  {_cat_label(by_id[i]['category'])}")
    m = by_id[mid]
    st.markdown("### " + m["title"])
    st.caption(trf("📁 {0} › {1}", store.dept, _cat_label(m["category"])))
    if m.get("subject"):
        st.markdown(trf("**Subject / Paper:** {0}", m["subject"]))
    if m.get("description"):
        st.info(m["description"])
    st.caption(trf("Uploaded by {0} on {1} · {2}", m.get("uploaded_by", "-"), m["uploaded_at"], _fmt_size(m["size"])))
    data = _material_bytes(store.dept, mid, m["uploaded_at"])
    if data is None:
        st.warning(tr("File is missing in storage."))
    else:
        with st.expander(tr("🔍 Preview Material"), expanded=True):
            _preview(store, m, mid, data)
        st.download_button(trf("⬇️ Download {0}", m["filename"]), data, file_name=m["filename"],
                           key=f"dlm_file_{mid}_{m.get('path', '')}", **STRETCH)


# ------------------------------------------------------------------ teachers / admin: upload + manage
def render_materials_manager(store, user):
    banner(tr("📤 Upload Study Materials"),
           trf("Department of {0} — add syllabus, notes and other materials to this department's folders", store.dept))
    if "mat_ok" in ss:
        n, cat = ss.pop("mat_ok")
        st.success(trf("Uploaded {0} file(s) to the “{1}” folder.", n, _cat_label(cat)))
    if "mat_msg" in ss:
        st.success(tr(ss.pop("mat_msg")))
    t_up, t_manage = st.tabs([tr("📤 Upload"), tr("🗂️ Manage uploaded files")])

    with t_up:
        st.caption(trf("Files are saved only in the {0} department's own folders — other departments never see them.", store.dept))
        ver = ss.setdefault("mat_ver", 0)
        with st.form(f"mat_upload_{ver}"):
            cat = st.selectbox(tr("Folder (category)"), list(MATERIAL_CATEGORIES),
                               format_func=lambda c: "📁 " + _cat_label(c))
            title = st.text_input(tr("Title (optional if you upload several files)"))
            c1, c2 = st.columns(2)
            subject = c1.text_input(tr("Subject / Paper (optional)"), placeholder=tr("e.g. Mechanics · PHYS-101"))
            sem = c2.selectbox(tr("Semester"), SEMESTERS, format_func=_sem_label)
            desc = st.text_area(tr("Description (optional)"))
            files = st.file_uploader(tr("Choose file(s) to upload"), type=MATERIAL_EXTS, accept_multiple_files=True)
            go = st.form_submit_button(tr("⬆️ Upload"), **STRETCH)
        st.caption(trf("Allowed: PDF, Word, PowerPoint, Excel, text, images, ZIP · max {0} MB per file", MAX_MATERIAL_MB))
        if go:
            if not files:
                st.error(tr("Please choose at least one file."))
            else:
                done = 0
                for f in files:
                    ext = Path(f.name).suffix.lower().lstrip(".")
                    if ext not in MATERIAL_EXTS:
                        st.error(trf("'{0}': file type not allowed.", f.name))
                    elif f.size > MAX_MATERIAL_MB * 1024 * 1024:
                        st.error(trf("'{0}' is larger than {1} MB and was skipped.", f.name, MAX_MATERIAL_MB))
                    else:
                        stem = Path(f.name).stem
                        name = (title.strip() if title.strip() and len(files) == 1
                                else f"{title.strip()} – {stem}" if title.strip() else stem)
                        store.add_material({"title": name, "category": cat, "subject": subject.strip(),
                                            "semester": sem, "description": desc.strip(),
                                            "uploaded_by": user["username"]}, f.name, f.getvalue())
                        done += 1
                if done:
                    ss["mat_ok"] = (done, cat)
                    ss["mat_ver"] = ver + 1
                    st.rerun()

    with t_manage:
        mats = store.materials()
        if not mats:
            st.info(tr("No materials uploaded yet."))
            return
        st.metric(tr("Files in this department"), len(mats))
        show_df(pd.DataFrame([{
            "ID": m["id"], "Title": m["title"], "Folder": _cat_label(m["category"]),
            "Semester": _sem_label(m["semester"]), "Size": _fmt_size(m["size"]), "Uploaded": m["uploaded_at"][:10],
        } for m in mats]))
        by_id = {m["id"]: m for m in mats}
        mid = st.selectbox(tr("Select material"), list(by_id), key="mat_edit_sel",
                           format_func=lambda i: f"{i} · {by_id[i]['title']}")
        m = by_id[mid]
        st.caption(tr("To move a file to another folder, delete it and upload it again."))
        with st.form(f"mat_edit_{mid}"):
            e_title = st.text_input(tr("Title"), value=m["title"])
            e_subject = st.text_input(tr("Subject / Paper (optional)"), value=m.get("subject", ""))
            e_sem = st.selectbox(tr("Semester"), SEMESTERS, index=SEMESTERS.index(m["semester"]),
                                 format_func=_sem_label)
            e_desc = st.text_area(tr("Description (optional)"), value=m.get("description", ""))
            a, b = st.columns(2)
            save = a.form_submit_button(tr("💾 Save changes"), **STRETCH)
            confirm = b.checkbox(tr("Confirm deletion"))
            delete = b.form_submit_button(tr("🗑️ Delete"), **STRETCH)
        if save:
            if not e_title.strip():
                st.error(tr("Title cannot be empty."))
            else:
                store.update_material(mid, {"title": e_title.strip(), "subject": e_subject.strip(),
                                            "semester": e_sem, "description": e_desc.strip()})
                ss["mat_msg"] = "Updated."
                st.rerun()
        if delete:
            if confirm:
                store.delete_material(mid)
                ss["mat_msg"] = "Deleted."
                st.rerun()
            else:
                st.warning(tr("Tick **Confirm deletion** first."))


# ======================================================================
# VIEWS/TESTS — Teacher: create and manage tests - question selection, opening/closing time, time limit, shuffling.
# ======================================================================
STATUS_LABELS = {"draft": "Draft", "scheduled": "Scheduled", "open": "Open", "closed": "Closed"}


def _status(t):
    return "draft" if not t.get("published") else test_status(t, now())


def _editor(store, prefix, test=None):
    """Draws the test form. Returns the data dict when the teacher presses Save, else None."""
    qs = store.questions()
    if not qs:
        st.warning(tr("Add questions in the Question Creator first — a test is made from the question bank."))
        return None
    by_id = {q["id"]: q for q in qs}
    t = test or {}
    k = lambda n: f"{prefix}_{n}"
    st.caption(trf("All dates and times are in {0}.", TIMEZONE))
    title = st.text_input(tr("Test title"), value=t.get("title", ""), placeholder=tr("e.g. Internal Assessment 1"), key=k("title"))
    instr = st.text_area(tr("Instructions for students (optional)"), value=t.get("instructions", ""), key=k("instr"))
    default = [i for i in t.get("question_ids", list(by_id)) if i in by_id]
    chosen = st.multiselect(tr("Questions in this test"), list(by_id), default=default, key=k("qs"),
                            format_func=lambda i: f"Q{by_id[i]['number']} · {by_id[i]['question'][:60]} ({by_id[i]['max_marks']:.1f})")
    st.caption(trf("Total marks: {0:.1f}", sum(by_id[i]["max_marks"] for i in chosen)))

    o, c = parse_dt(t.get("open_at")), parse_dt(t.get("close_at"))
    c1, c2 = st.columns(2)
    use_open = c1.checkbox(tr("Set an opening time"), value=bool(o), key=k("use_open"))
    open_at = ""
    if use_open:
        base = o or now().replace(second=0, microsecond=0)
        od = c1.date_input(tr("Opens on"), value=base.date(), key=k("od"))
        ot = c1.time_input(tr("Opening time"), value=base.time(), key=k("ot"))
        open_at = f"{od} {ot.strftime('%H:%M')}:00"
    use_close = c2.checkbox(tr("Set a closing time"), value=bool(c), key=k("use_close"))
    close_at = ""
    if use_close:
        base = c or (now() + timedelta(days=1)).replace(second=0, microsecond=0)
        cd = c2.date_input(tr("Closes on"), value=base.date(), key=k("cd"))
        ct = c2.time_input(tr("Closing time"), value=base.time(), key=k("ct"))
        close_at = f"{cd} {ct.strftime('%H:%M')}:00"

    dur = st.number_input(tr("Time limit in minutes (0 = no time limit)"), min_value=0, max_value=600, step=5,
                          value=int(t.get("duration_min") or 0), key=k("dur"))
    s1, s2 = st.columns(2)
    shuf_q = s1.checkbox(tr("Shuffle the order of questions"), value=bool(t.get("shuffle_questions")), key=k("sq"))
    shuf_o = s2.checkbox(tr("Shuffle the options of MCQs"), value=bool(t.get("shuffle_options")), key=k("so"))
    published = st.checkbox(tr("Publish (visible to students)"), value=t.get("published", True), key=k("pub"))
    if dur and not store.has_roster():
        st.warning(tr("There is no student roster yet, so a student could restart the timer by refreshing the page. "
                      "Import a class list (👥 Students) to enforce the time limit."))
    if st.button(tr("💾 Save test"), type="primary", key=k("save"), **STRETCH):
        if not title.strip():
            st.error(tr("Please give the test a title."))
        elif not chosen:
            st.error(tr("Select at least one question."))
        elif open_at and close_at and parse_dt(close_at) <= parse_dt(open_at):
            st.error(tr("The closing time must be after the opening time."))
        else:
            return {"title": title.strip(), "instructions": instr.strip(),
                    "question_ids": sorted(chosen, key=lambda i: natural_key(by_id[i]["number"])),
                    "open_at": open_at, "close_at": close_at, "duration_min": int(dur),
                    "shuffle_questions": shuf_q, "shuffle_options": shuf_o, "published": published}
    return None


def render_tests_manager(store, user):
    banner(tr("🧪 Tests"), trf("Department of {0} — schedule tests, set time limits and choose their questions", store.dept))
    if "test_msg" in ss:
        st.success(tr(ss.pop("test_msg")))
    t_new, t_manage = st.tabs([tr("➕ Create test"), tr("📋 Manage tests")])

    with t_new:
        ver = ss.setdefault("test_ver", 0)
        data = _editor(store, f"newt{ver}")
        if data:
            store.add_test({**data, "created_by": user["username"]})
            ss["test_msg"] = "Test saved."
            ss["test_ver"] = ver + 1
            st.rerun()

    with t_manage:
        tests = store.tests()
        if not tests:
            st.info(tr("No tests yet. Create one in the first tab — until then students see one general test with all questions."))
            return
        counts = {}
        for s in store.submissions():
            counts[s.get("test_id")] = counts.get(s.get("test_id"), 0) + 1
        by_q = {q["id"]: q for q in store.questions()}
        show_df(pd.DataFrame([{
            "ID": t["id"], "Title": t["title"], "Status": tr(STATUS_LABELS[_status(t)]),
            "Opens": (t.get("open_at") or "—")[:16], "Closes": (t.get("close_at") or "—")[:16],
            "Minutes": str(t.get("duration_min") or "—"), "Questions": len(t["question_ids"]),
            "Marks": f"{sum(by_q[i]['max_marks'] for i in t['question_ids'] if i in by_q):.1f}",
            "Submissions": counts.get(t["id"], 0),
        } for t in tests]))
        by_id = {t["id"]: t for t in tests}
        tid = st.selectbox(tr("Select test"), list(by_id), key="test_sel", format_func=lambda i: f"{i} · {by_id[i]['title']}")
        t = by_id[tid]
        data = _editor(store, f"edit_{tid}", t)
        if data:
            store.update_test(tid, data)
            ss["test_msg"] = "Test updated."
            st.rerun()
        st.markdown("---")
        ok = st.checkbox(tr("Confirm deletion"), key=f"deltest_ok_{tid}")
        if st.button(tr("🗑️ Delete test"), key=f"deltest_{tid}", **STRETCH):
            if ok:
                store.delete_test(tid)
                ss["test_msg"] = "Test deleted."
                st.rerun()
            else:
                st.warning(tr("Tick **Confirm deletion** first."))
        st.caption(tr("Deleting a test does not delete the answers students already submitted."))


# ======================================================================
# VIEWS/ROSTER — Teacher: class roster. Importing it switches the department to roll-number + PIN student login.
# ======================================================================
_TEMPLATE = "roll,name,semester\n101,Rahul Sharma,1\n102,Ananya Das,1\n"
_ROLL = ("roll", "roll no", "roll no.", "roll number", "rollno", "id", "student id", "reg no", "registration no")
_NAME = ("name", "student name", "student", "full name")
_SEM = ("semester", "sem", "section", "class")


def _parse(text):
    """CSV / tab / semicolon text -> [{roll, name, semester}]. Header row optional."""
    text = text.lstrip("\ufeff").strip()
    if not text:
        return []
    first = text.splitlines()[0]
    delim = max(",\t;", key=first.count) if any(d in first for d in ",\t;") else ","
    rows = [[c.strip() for c in r] for r in csv.reader(io.StringIO(text), delimiter=delim) if any(c.strip() for c in r)]
    ri, ni, si, start = 0, 1, 2, 0
    head = [c.lower() for c in rows[0]]
    if any(h in _ROLL for h in head) and any(h in _NAME for h in head):
        ri = next(i for i, h in enumerate(head) if h in _ROLL)
        ni = next(i for i, h in enumerate(head) if h in _NAME)
        si = next((i for i, h in enumerate(head) if h in _SEM), None)
        start = 1
    out = []
    for r in rows[start:]:
        if len(r) > max(ri, ni):
            out.append({"roll": r[ri], "name": r[ni], "semester": r[si] if si is not None and len(r) > si else ""})
    return out


def _show_credentials():
    creds = ss.get("roster_creds")
    if not creds:
        return
    st.warning(tr("🔑 Write down or download these PINs NOW. They are stored only in scrambled form and cannot be shown again "
                  "(you can always generate a new PIN for a student)."))
    df = pd.DataFrame(creds).rename(columns={"roll": "Roll", "name": "Name", "pin": "PIN"})
    show_df(df)
    st.download_button(tr("📥 Download PIN sheet (CSV)"), df.to_csv(index=False).encode("utf-8-sig"),
                       file_name="student_pins.csv", mime="text/csv", **STRETCH)
    if st.button(tr("✅ I have saved the PINs — clear them from the screen"), **STRETCH):
        ss.pop("roster_creds", None)
        st.rerun()


def render_roster_manager(store, user):
    banner(tr("👥 Student Roster & Logins"), trf("Department of {0} — class list with roll numbers and private PINs", store.dept))
    roster = store.roster()
    if roster:
        st.success(trf("Student login is ON: {0} student(s) on the roster. Only they can take tests here.", len(roster)))
    else:
        st.info(tr("No roster yet — students type their own name and roll number. Import a class list to switch on "
                   "roll-number + PIN login (this also enforces one attempt per student and test time limits)."))
    _show_credentials()
    t_import, t_list = st.tabs([tr("📥 Import class list"), tr("👥 Students")])

    with t_import:
        st.caption(tr("Columns: roll, name, and optionally semester. A header row is recommended."))
        st.download_button(tr("📄 Download CSV template"), _TEMPLATE.encode("utf-8"), file_name="roster_template.csv",
                           mime="text/csv", **STRETCH)
        up = st.file_uploader(tr("Upload class list (CSV)"), type=["csv", "txt"], key="roster_file")
        pasted = st.text_area(tr("…or paste it here (one student per line: roll, name, semester)"), key="roster_paste", height=120)
        reset = st.checkbox(tr("Also generate new PINs for students who are already on the roster"), key="roster_reset")
        if st.button(tr("📥 Import students"), type="primary", **STRETCH):
            text = up.getvalue().decode("utf-8-sig", errors="replace") if up is not None else pasted
            rows = _parse(text)
            if not rows:
                st.error(tr("No students found. Check the columns and try again."))
            else:
                with st.spinner(tr("Creating logins…")):
                    creds, updated = store.import_students(rows, reset_existing=reset)
                ss["roster_creds"] = creds
                st.success(trf("Imported: {0} new, {1} updated.", len(creds), updated))
                st.rerun()

    with t_list:
        roster = store.roster()
        if not roster:
            st.info(tr("The roster is empty."))
        else:
            q = st.text_input(tr("Search roll or name"), key="roster_q").strip().lower()
            items = [(k, v) for k, v in sorted(roster.items()) if not q or q in k.lower() or q in v["name"].lower()]
            show_df(pd.DataFrame([{"Roll": v["roll"], "Name": v["name"], "Semester": v.get("semester", ""),
                                   "Added": v.get("created", "")[:10]} for _, v in items]))
            if items:
                by_key = dict(items)
                key = st.selectbox(tr("Select student"), list(by_key), key="roster_sel",
                                   format_func=lambda k: f"{by_key[k]['roll']} · {by_key[k]['name']}")
                c1, c2 = st.columns(2)
                if c1.button(tr("🔑 Generate new PIN"), **STRETCH):
                    pin = store.reset_student_pin(key)
                    ss["roster_creds"] = [{"roll": by_key[key]["roll"], "name": by_key[key]["name"], "pin": pin}]
                    st.rerun()
                ok = c2.checkbox(tr("Confirm deletion"), key=f"roster_del_ok_{key}")
                if c2.button(tr("🗑️ Remove student"), **STRETCH):
                    if ok:
                        store.delete_student(key)
                        st.rerun()
                    else:
                        st.warning(tr("Tick **Confirm deletion** first."))
        st.markdown("---")
        with st.form("roster_add_one", clear_on_submit=True):
            st.markdown(tr("#### ➕ Add one student"))
            a, b, c = st.columns([1, 2, 1])
            roll = a.text_input(tr("Roll Number"))
            name = b.text_input(tr("Student Name"))
            sem = c.selectbox(tr("Semester"), SEMESTERS, format_func=lambda s: tr("General") if s == "General" else trf("Semester {0}", s))
            add = st.form_submit_button(tr("Add student"), **STRETCH)
        if add:
            creds, _ = store.import_students([{"roll": roll, "name": name, "semester": "" if sem == "General" else sem}])
            if creds:
                ss["roster_creds"] = creds
                st.rerun()
            else:
                st.error(tr("Enter a roll number and a name (a student with this roll may already exist)."))
        if roster:
            st.markdown("---")
            st.caption(tr("Removing the whole roster switches this department back to anonymous mode (students type their own name and roll)."))
            ok = st.checkbox(tr("Confirm deletion"), key="roster_clear_ok")
            if st.button(tr("🗑️ Remove the whole roster"), **STRETCH):
                if ok:
                    store.clear_roster()
                    st.rerun()
                else:
                    st.warning(tr("Tick **Confirm deletion** first."))


# ======================================================================
# VIEWS/GUIDE — Help content: step-by-step guide (sidebar), FAQ page and the public reviews page.
# ======================================================================
# ---------------------------------------------------------------------------- step-by-step guide
GUIDE = {
    "student": [
        "Choose your language — English or বাংলা — at the top of this panel.",
        "On **Home**, select your department and press **Enter Student Portal**.",
        "Sign in with the roll number and PIN given by your teacher. If no class list exists yet, just type your name and roll number.",
        "Open **Take Assessment**, choose a test and press **Start test**. For timed tests the clock starts at once — do not refresh the page.",
        "Answer every question. Upload your handwritten pages or code file where asked, then press **Review My Answers**.",
        "Check your answers, edit anything you want, tick the confirmation box and press **Final Submit**. Save your Submission ID and PIN if they are shown.",
        "When your teacher finishes marking, open **My Report Card** to see your marks and download your report card.",
        "Open **Study Materials** any time to download your department's syllabus, notes and question papers.",
    ],
    "teacher": [
        "Select your department on **Home**, open **Faculty Login** and sign in with the username and temporary password from the administrator. Choose a new password when asked.",
        "**Question Creator:** add questions with a number, marks, type and answer key — or import them from a PDF.",
        "**Students:** import your class list (CSV) and download the PIN sheet — PINs are shown only once.",
        "**Tests:** create a test — choose its questions, opening and closing time, and time limit — and publish it.",
        "**Upload Materials:** put the syllabus, notes and question papers in your department's folders.",
        "**Evaluation:** open each submission, give marks and remarks to written and code answers, then press **Finalise** to create the report card.",
        "**Analytics:** see averages, score distribution, weak questions and test comparison, and download the results as CSV.",
        "Sign out from **Account** when you finish, especially on a shared computer.",
    ],
    "admin": [
        "Open **Faculty Login** and sign in as `admin`; set a new permanent password.",
        "In **Admin Console → Faculty Accounts**, choose a department first, then create each teacher's username and temporary password.",
        "Use **Reset password** if a teacher forgets theirs, and **Delete account** when someone leaves.",
        "In **Storage & Backup**, press **Test connection** after any setup change and **Back up now** before big changes. Restore only when really needed.",
        "Check the **Audit Log** now and then for failed sign-ins and other security events.",
        "Remove inappropriate entries from **Reviews**.",
    ],
}
ROLE_LABELS = {"student": "Student", "teacher": "Teacher", "admin": "Administrator"}


def sidebar_guide(user, dept):
    """Expandable step-by-step guide for the left panel; opens on the steps that match the signed-in role."""
    default = "admin" if user and user["role"] == "admin" else "teacher" if user else "student"
    with st.expander(tr("📖 How to use this portal — step by step")):
        who = st.selectbox(tr("I am a…"), list(ROLE_LABELS), index=list(ROLE_LABELS).index(default),
                           format_func=lambda r: tr(ROLE_LABELS[r]), key=f"guide_who_{lang()}_{default}")
        st.markdown("\n".join(f"{i}. {tr(step)}" for i, step in enumerate(GUIDE[who], 1)))
        st.caption(tr("More answers are in ❓ FAQ."))


# ---------------------------------------------------------------------------- FAQ
FAQ = [
    ("🎓 Students", [
        ("I forgot my PIN. What should I do?",
         "Ask your teacher to open **Students**, select your name and press **Generate new PIN**. Your old PIN stops working."),
        ("What happens if I refresh the page during a test?",
         "Answers you have not submitted are lost, but the test clock keeps running. Sign in again and press **Resume test**. Avoid refreshing and keep your internet on."),
        ("What if the time ends while I am writing?",
         "Your answers are submitted automatically and marked as auto-submitted. If the page could not react immediately, the submission is also marked late and your teacher decides what to do."),
        ("Can I take a test twice?",
         "No — each test allows one attempt per student. If something went wrong, ask your teacher; they can remove your submission so you can try again."),
        ("Why can't I see the test I am looking for?",
         "A test appears only after the teacher publishes it. It can also be **not open yet** or **closed** — the dates are shown on the test card (Indian time)."),
        ("Where can I find my marks and report card?",
         "Under **My Report Card**, after your teacher has finalised the evaluation. Until then it shows that evaluation is pending."),
        ("My name is in Bengali. Which report card should I download?",
         "Use the **Printable report card (HTML)**: open it and choose Print → Save as PDF. It shows Bengali letters correctly; the plain PDF may not."),
        ("Which files can I upload with my answers?",
         "Handwritten answers: PDF, PNG or JPG. Code: .py or .txt files. Each file can be up to 10 MB. Uploaded code is only stored for your teacher — it is never run."),
        ("I cannot find my department's study materials.",
         "Select the right department on **Home** first. Materials are kept separately for each department; if the folder is empty, your teacher has not uploaded anything yet."),
    ]),
    ("👨\u200d🏫 Teachers", [
        ("I forgot my password.",
         "Ask the administrator to reset it in **Admin Console → Faculty Accounts**. You will get a temporary password and must choose a new one at your next login."),
        ("How do I let a student retake a test?",
         "Open **Evaluation**, choose the student's submission and use **Delete submission** in the danger zone. The student's attempt is cleared too, so they can start again."),
        ("How do I switch student login on or off?",
         "Import a class list in **Students** to switch roll-number + PIN login on. Removing the whole roster switches back to anonymous mode, where students type their own name and roll."),
        ("Does the time limit work without a class list?",
         "Not reliably: without a class list the clock starts in the student's browser and a refresh can restart it. Import a class list to enforce time limits."),
        ("What happens to submissions if I edit or delete a question or test?",
         "Nothing — every submission keeps its own copy of the paper, so marks and report cards stay correct."),
        ("Can I upload large video lectures?",
         "Study materials accept PDF, Word, PowerPoint, Excel, text, images and ZIP up to 25 MB per file. For videos, upload a document that contains the link."),
    ]),
    ("🛡️ Administrators", [
        ("I forgot the admin password.",
         "Put a new value for `ADMIN_RESET_PASSWORD` in Streamlit Secrets, save, and sign in with it; then choose a new password."),
        ("Is the data safe? Where is it stored?",
         "Records and files are stored in your Supabase project. Passwords and PINs are stored in scrambled form, sign-ins are locked after repeated mistakes, and automatic backups are kept. Download a backup now and then for extra safety."),
        ("How do backups and restore work?",
         "A backup is made automatically when the app is used and the last one is over 24 hours old; the latest 15 are kept. Restoring replaces all records with the backup (after taking a safety copy) and needs you to type RESTORE."),
    ]),
]


def render_faq():
    banner(tr("❓ Frequently Asked Questions"), tr("Quick answers for students, teachers and administrators"))
    q = st.text_input(tr("Search the questions"), key=f"faq_q_{lang()}").strip().lower()
    shown = 0
    for title, items in FAQ:
        rows = [(tr(a), tr(b)) for a, b in items if not q or q in tr(a).lower() or q in tr(b).lower()]
        if not rows:
            continue
        st.markdown(f"#### {tr(title)}")
        for question, answer in rows:
            with st.expander(question):
                st.markdown(answer)
            shown += 1
    if not shown:
        st.info(tr("No question matches your search."))
    st.caption(tr("Still stuck? Please ask your department teacher, or write a review with your question."))


# ---------------------------------------------------------------------------- reviews
REVIEW_ROLES = {"student": "Student", "teacher": "Teacher", "other": "Parent / Other"}
REVIEW_COOLDOWN = 600       # seconds between two reviews from the same browser session
_MD_SPECIAL = re.compile(r"([\\`*_\[\]()#!|~$<>&])")


def _plain(text):
    """Make user text safe for markdown: no links, images, HTML or formatting - only plain text."""
    return _MD_SPECIAL.sub(r"\\\1", text).replace("\n", "  \n")


def render_reviews(user):
    banner(tr("⭐ Reviews & Feedback"), tr("Share your experience with the portal — your review helps us improve it"))
    try:
        reviews = list_reviews()
    except StorageError as e:
        st.error(str(e))
        return
    if reviews:
        total = len(reviews)
        avg = sum(r["rating"] for _, r in reviews) / total
        c1, c2 = st.columns(2)
        c1.metric(tr("Average rating"), f"{avg:.1f} / 5")
        c2.metric(tr("Total reviews"), total)
        for n in range(5, 0, -1):
            cnt = sum(1 for _, r in reviews if r["rating"] == n)
            a, b, c = st.columns([1, 6, 1])
            a.markdown(f"{n} ⭐")
            b.progress(cnt / total)
            c.markdown(str(cnt))
    else:
        st.info(tr("No reviews yet — be the first to write one!"))

    st.markdown(tr("#### ✍️ Write a review"))
    ver = ss.setdefault("rv_ver", 0)
    with st.form(f"review_form_{ver}"):
        a, b = st.columns(2)
        name = a.text_input(tr("Your name (optional)"), max_chars=60)
        role = b.selectbox(tr("I am a…"), list(REVIEW_ROLES), format_func=lambda r: tr(REVIEW_ROLES[r]), key=f"rv_role_{lang()}_{ver}")
        c, d = st.columns(2)
        dept_opts = [""] + DEPARTMENTS
        dept = c.selectbox(tr("Department (optional)"), dept_opts, key=f"rv_dept_{lang()}_{ver}",
                           format_func=lambda x: tr("Not specified") if not x else dname(x))
        rating = d.radio(tr("Your rating"), [5, 4, 3, 2, 1], horizontal=True, format_func=lambda n: "⭐" * n, key=f"rv_rating_{ver}")
        comment = st.text_area(tr("Your review"), max_chars=600, placeholder=tr("What worked well? What can be improved?"))
        send = st.form_submit_button(tr("📨 Submit review"), **STRETCH)
    st.caption(tr("Maximum 600 characters. Please be respectful — reviews are public."))
    if send:
        wait = REVIEW_COOLDOWN - (time.time() - ss.get("rv_last", 0))
        if len(comment.strip()) < 5:
            st.error(tr("Please write a short comment (at least 5 characters)."))
        elif wait > 0:
            st.error(tr("Please wait a few minutes before posting another review."))
        else:
            add_review(name, role, dept, rating, comment)
            ss["rv_last"] = time.time()
            ss["rv_ver"] = ver + 1
            ss["rv_thanks"] = True
            st.rerun()
    if ss.pop("rv_thanks", False):
        st.success(tr("Thank you! Your review has been added."))

    if reviews:
        st.markdown("---")
        shown = ss.setdefault("rv_shown", 10)
        admin_view = is_admin(user)
        for key, r in reviews[:shown]:
            who = r["name"] or tr("Anonymous")
            meta = " · ".join(x for x in [tr(REVIEW_ROLES.get(r["role"], "Parent / Other")), dname(r["dept"]) if r["dept"] else "", r["created"][:10]] if x)
            st.markdown(f"{'⭐' * r['rating']}  **{_plain(who)}**")
            st.caption(_plain(meta))
            st.markdown(_plain(r["comment"]))
            st.markdown("<hr style='margin:6px 0;opacity:.25'>", unsafe_allow_html=True)
            if admin_view and st.button(tr("🗑️ Delete review"), key=f"rvdel_{key}"):
                delete_review(key)
                st.success(tr("Review deleted."))
                st.rerun()
        if len(reviews) > shown and st.button(tr("Show more reviews"), **STRETCH):
            ss["rv_shown"] = shown + 10
            st.rerun()


# ======================================================================
# VIEWS/LIBRARY — Departmental library - public catalogue (OPAC), digital copies, 'My Account', reservations and book requests.
# ======================================================================
SHOW_MAX = 300


# ------------------------------------------------------------------ shared helpers (also used by the librarian pages)
@st.cache_data(max_entries=8, ttl=180, show_spinner=False)
def catalogue_data(dept, version):
    lib = LibraryStore(dept)
    return lib.books(), lib.active_loans()


def book_state(book, loan):
    """'Issued' / 'Available' / 'Lost' / 'Withdrawn' / 'Reference only'."""
    if book.get("status", "In library") != "In library":
        return book["status"]
    if loan:
        return "Issued"
    return "Available" if book.get("lendable", True) else "Reference only"


def group_titles(books, loans):
    """[{key, book (first copy), copies:[...], available:int}] grouped by title + authors + edition."""
    by_acc = {l["accession_no"]: l for l in loans}
    groups = {}
    for b in books:
        g = groups.setdefault(LibraryStore.title_key(b), {"key": LibraryStore.title_key(b), "book": b, "copies": [], "available": 0})
        g["copies"].append(b)
        if book_state(b, by_acc.get(b["accession_no"])) == "Available":
            g["available"] += 1
    return list(groups.values()), by_acc


def msg(key, args):
    return trf(LIB_MSG[key], *args)


@st.cache_data(max_entries=40, ttl=900, show_spinner=False)
def _ebook_page(dept, acc, stamp, page):
    import pypdfium2 as pdfium
    pdf = pdfium.PdfDocument(LibraryStore(dept).read_ebook(acc))
    n = len(pdf)
    img = pdf[min(page, n - 1)].render(scale=1.5).to_pil().convert("RGB")
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return buf.getvalue(), n


def _details(book):
    rows = [("Accession No.", book["accession_no"]), ("Author(s)", book.get("authors")), ("Edition", book.get("edition")),
            ("Volume", book.get("volume")), ("Publisher", book.get("publisher")), ("Place of publication", book.get("place")),
            ("Year", book.get("year")), ("Pages", book.get("pages")), ("ISBN", book.get("isbn")), ("Class No.", book.get("class_no")),
            ("Book No.", book.get("book_no")), ("Subject", book.get("subject")), ("Keywords", book.get("keywords")),
            ("Language", tr(book.get("language", "")) if book.get("language") else ""), ("Type", tr(book.get("resource_type", "")) if book.get("resource_type") else "")]
    c1, c2 = st.columns(2)
    shown = [(k, v) for k, v in rows if v not in (None, "", 0)]
    for i, (k, v) in enumerate(shown):
        (c1 if i % 2 == 0 else c2).markdown(f"**{tr(k)}:** {v}")


# ------------------------------------------------------------------ catalogue
def _catalogue_tab(lib, student):
    books, loans = catalogue_data(lib.dept, lib.version())
    if not books:
        st.info(tr("The library catalogue of this department is empty. Please check back later."))
        return
    groups, by_acc = group_titles(books, loans)
    c1, c2, c3, c4 = st.columns([3, 2, 2, 2])
    q = c1.text_input(tr("Search title, author, subject, ISBN or accession no."), key=f"lib_q_{lang()}").strip().lower()
    subjects = sorted({b.get("subject", "") for b in books if b.get("subject")})
    subj = c2.selectbox(tr("Subject"), [""] + subjects, key=f"lib_subj_{lang()}", format_func=lambda x: tr("All subjects") if not x else x)
    langs = sorted({b.get("language", "") for b in books if b.get("language")})
    lng = c3.selectbox(tr("Language"), [""] + langs, key=f"lib_lang_{lang()}", format_func=lambda x: tr("All languages") if not x else tr(x))
    avail = c4.selectbox(tr("Availability"), ["all", "available"], key=f"lib_av_{lang()}",
                         format_func=lambda x: tr("All books") if x == "all" else tr("Available now"))

    def hit(g):
        b = g["book"]
        hay = " ".join(str(b.get(k, "")) for k in ("title", "subtitle", "authors", "subject", "keywords", "isbn", "publisher", "class_no")).lower()
        hay += " " + " ".join(c["accession_no"].lower() for c in g["copies"])
        return ((not q or q in hay) and (not subj or b.get("subject") == subj) and (not lng or b.get("language") == lng)
                and (avail == "all" or g["available"] > 0))
    found = [g for g in groups if hit(g)]
    st.caption(trf("{0} title(s) · {1} copies in the department library", len(found), sum(len(g["copies"]) for g in found)))
    if not found:
        st.warning(tr("No book matches your search."))
        return
    found = found[:SHOW_MAX]
    show_df(pd.DataFrame([{"Title": g["book"]["title"], "Author(s)": g["book"].get("authors", ""), "Edition": g["book"].get("edition", ""),
                           "Year": g["book"].get("year", ""), "Subject": g["book"].get("subject", ""),
                           "Copies": len(g["copies"]), "Available": g["available"]} for g in found]))
    pick = st.selectbox(tr("Open a book to see its details"), range(len(found)), key=f"lib_pick_{lang()}",
                        format_func=lambda i: f"{found[i]['book']['title']} — {found[i]['book'].get('authors', '')}")
    g = found[pick]
    b = g["book"]
    st.markdown("### " + b["title"] + (f" — {b['subtitle']}" if b.get("subtitle") else ""))
    _details(b)
    st.markdown(tr("##### 📚 Copies"))
    show_df(pd.DataFrame([{"Accession No.": c["accession_no"], "Copy": c.get("copy_no", ""), "Location": c.get("location", ""),
                           "Status": tr(book_state(c, by_acc.get(c["accession_no"]))),
                           "Due date": by_acc[c["accession_no"]]["due_on"] if c["accession_no"] in by_acc else ""} for c in g["copies"]]))
    if g["available"] == 0 and any(c.get("lendable", True) and c.get("status", "In library") == "In library" for c in g["copies"]):
        if student:
            if st.button(tr("📌 Reserve this book"), key=f"lib_hold_{g['key']}", **STRETCH):
                ok, key, args = lib.place_hold(g["copies"][0]["accession_no"], student["key"])
                (st.success if ok else st.warning)(msg(key, args))
        else:
            st.info(tr("All copies are issued. Sign in with your roll number and PIN to reserve this book."))
    _ebook_block(lib, g["copies"])


def _ebook_block(lib, copies):
    ebooks = [c for c in copies if c.get("ebook")]
    if not ebooks:
        return
    e = ebooks[0]
    st.markdown(tr("##### 💻 Digital copy"))
    with st.expander(tr("📖 Read online"), expanded=False):
        try:
            _, n = _ebook_page(lib.dept, e["accession_no"], e["ebook"]["size"], 0)
            page = 1
            if n > 1:
                page = st.number_input(tr("Page"), 1, n, 1, key=f"lib_pg_{e['accession_no']}")
                st.caption(trf("of {0} page(s)", n))
            png, _ = _ebook_page(lib.dept, e["accession_no"], e["ebook"]["size"], int(page) - 1)
            st.image(png)
        except Exception:
            st.warning(tr("Preview not available for this digital copy."))
    if e["ebook"].get("download"):
        data = lib.read_ebook(e["accession_no"])
        if data:
            st.download_button(trf("⬇️ Download {0}", e["ebook"]["name"]), data, file_name=e["ebook"]["name"], mime="application/pdf",
                               key=f"lib_dl_{e['accession_no']}", **STRETCH)
    else:
        st.caption(tr("This digital copy can be read online only."))


# ------------------------------------------------------------------ my account
def _account_tab(lib, student):
    if not student:
        st.info(tr("Sign in with your roll number and PIN (on the Take Assessment page) to see your library account."))
        return
    member = lib.get_member(student["key"])
    if not member:
        st.warning(tr("You are not a library member yet. Please ask the librarian to register you."))
        return
    s = lib.settings()
    loans = lib.loans()
    mine = [l for l in loans if l["member_id"] == member["id"]]
    active = [l for l in mine if not l.get("returned_on")]
    books = {b["accession_no"]: b for b in lib.books()}
    today = pd.Timestamp(time.strftime("%Y-%m-%d"))
    c1, c2, c3 = st.columns(3)
    c1.metric(tr("Books with you"), f"{len(active)} / {s['max_books'].get(member['type'], 3)}")
    c2.metric(tr("Unpaid fines"), f"₹{lib.unpaid_fines(member['id'], loans):.2f}")
    c3.metric(tr("Loan period"), trf("{0} days", s["loan_days"].get(member["type"], 14)))
    st.markdown(tr("##### 📗 Books you have now"))
    if active:
        rows = []
        for l in active:
            due = pd.Timestamp(l["due_on"])
            late = max(0, (today - due).days)
            rows.append({"Accession No.": l["accession_no"], "Title": l["title"], "Issued": l["issued_on"], "Due date": l["due_on"],
                         "Days late": late, "Fine so far": f"₹{lib.fine_for(l, book=books.get(l['accession_no'])):.2f}"})
        show_df(pd.DataFrame(rows))
        pick = st.selectbox(tr("Renew a book"), [l["accession_no"] for l in active], key=f"lib_renew_{lang()}",
                            format_func=lambda a: f"{a} · {next(l['title'] for l in active if l['accession_no'] == a)}")
        if st.button(tr("🔄 Renew"), key="lib_renew_go", **STRETCH):
            ok, key, args, _ = lib.renew(pick, member["name"])
            (st.success if ok else st.error)(msg(key, args))
            if ok:
                st.rerun()
    else:
        st.info(tr("You have no books issued."))
    holds = [h for h in lib.holds() if h["member_id"] == member["id"] and h["status"] in ("waiting", "ready")]
    if holds:
        st.markdown(tr("##### 📌 Your reservations"))
        for h in holds:
            a, b = st.columns([4, 1])
            a.markdown(f"**{h['title']}** — " + (trf("ready for you until {0}", h["ready_until"]) if h["status"] == "ready" else tr("waiting")))
            if b.button(tr("Cancel"), key=f"lib_hc_{h['id']}"):
                lib.cancel_hold(h["id"])
                st.rerun()
    done = [l for l in mine if l.get("returned_on")]
    if done:
        st.markdown(tr("##### 🕘 Your borrowing history"))
        show_df(pd.DataFrame([{"Accession No.": l["accession_no"], "Title": l["title"], "Issued": l["issued_on"], "Returned": l["returned_on"],
                               "Fine": f"₹{float(l.get('fine') or 0):.2f}" if float(l.get("fine") or 0) else ""} for l in done[:100]]))


# ------------------------------------------------------------------ book requests
def _request_tab(lib, student):
    st.caption(tr("Cannot find a book? Suggest it — the librarian reviews every request."))
    with st.form("lib_request", clear_on_submit=True):
        title = st.text_input(tr("Title of the book"))
        author = st.text_input(tr("Author(s)"))
        note = st.text_area(tr("Why do you need it? (optional)"), max_chars=400)
        name = student["name"] + f" ({student['roll']})" if student else st.text_input(tr("Your name and roll number"))
        go = st.form_submit_button(tr("📨 Send request"), **STRETCH)
    if go:
        if len(title.strip()) < 3:
            st.error(tr("Please type the title of the book."))
        elif time.time() - ss.get("lib_req_last", 0) < 120:
            st.error(tr("Please wait a minute before sending another request."))
        else:
            lib.add_request(title, author, note, name)
            ss["lib_req_last"] = time.time()
            st.success(tr("Thank you! Your request has been sent to the librarian."))


def render_library(lib):
    banner(tr("📖 Departmental Library"), trf("Department of {0} — search the catalogue, read digital copies, reserve and request books", lib.dept))
    try:
        student = current_student(lib.dept)
        t_cat, t_acc, t_req = st.tabs([tr("🔍 Catalogue"), tr("👤 My Library Account"), tr("📝 Request a Book")])
        with t_cat:
            _catalogue_tab(lib, student)
        with t_acc:
            _account_tab(lib, student)
        with t_req:
            _request_tab(lib, student)
    except StorageError as e:
        st.error(str(e))


# ======================================================================
# VIEWS/LIBDESK — Library desk (teachers / admin): issue, return, renew, members, overdue & fines, reservations, requests, reports.
# ======================================================================
def _today():
    return pd.Timestamp(now().date())


def _late_days(loan):
    return max(0, (_today() - pd.Timestamp(loan["due_on"])).days)


def _csv(df, name, label):
    st.download_button(label, df.to_csv(index=False).encode("utf-8-sig"), file_name=name, mime="text/csv", key=f"dl_{name}", **STRETCH)


# ------------------------------------------------------------------ issue / return / renew
def _circulation_tab(lib, user):
    ver = ss.setdefault("lib_ver", 0)
    left, right = st.columns(2)
    with left:
        st.markdown(tr("#### 📤 Issue a book"))
        mid = st.text_input(tr("Member ID (roll number / staff ID)"), key=f"lib_im_{ver}").strip()
        acc = st.text_input(tr("Accession No. (scan or type)"), key=f"lib_ia_{ver}").strip()
        if mid:
            m = lib.get_member(mid)
            if m:
                s = lib.settings()
                out = [l for l in lib.active_loans() if l["member_id"] == m["id"]]
                st.caption(trf("👤 {0} · {1} · books out: {2}/{3} · unpaid fines: ₹{4:.2f}", m["name"], tr(LIB_MEMBER_TYPES.get(m["type"], m["type"])),
                               len(out), s["max_books"].get(m["type"], 3), lib.unpaid_fines(m["id"])))
            else:
                st.caption(tr("Member not found."))
        if acc:
            b = lib.get_book(acc)
            if b:
                st.caption(f"📘 {b['title']} — {b.get('authors', '')}")
        if st.button(tr("✅ Issue"), type="primary", key="lib_issue_go", disabled=not (mid and acc), **STRETCH):
            ok, key, args, _ = lib.issue(acc, mid, user["username"])
            (st.success if ok else st.error)(msg(key, args))
            if ok:
                ss["lib_ver"] = ver + 1
                ss["lib_flash"] = msg(key, args)
                st.rerun()
        if "lib_flash" in ss:
            st.success(ss.pop("lib_flash"))
    with right:
        st.markdown(tr("#### 📥 Return or renew a book"))
        racc = st.text_input(tr("Accession No. (scan or type)"), key=f"lib_ra_{ver}").strip()
        loan = lib.loan_for_book(racc) if racc else None
        if racc and not loan:
            st.caption(tr("This book is not currently issued."))
        if loan:
            book = lib.get_book(racc)
            fine = lib.fine_for(loan, book=book)
            st.info(trf("**{0}**\n\nIssued to **{1}** ({2}) on {3} · due **{4}** · renewals: {5}", loan["title"], loan["member_name"], loan["member_id"],
                        loan["issued_on"], loan["due_on"], loan.get("renewals", 0)))
            if fine > 0:
                st.warning(trf("Overdue by {0} day(s). Fine: ₹{1:.2f}", _late_days(loan), fine))
            collect = st.checkbox(tr("Fine collected now"), value=True, key=f"lib_col_{ver}") if fine > 0 else False
            c1, c2 = st.columns(2)
            if c1.button(tr("↩️ Return"), type="primary", key="lib_return_go", **STRETCH):
                ok, key, args, _, hold_for = lib.return_book(racc, user["username"], collect_now=collect)
                ss["lib_flash_r"] = (msg(key, args) + (f"  ·  ₹{fine:.2f}" if fine > 0 else ""), hold_for)
                ss["lib_ver"] = ver + 1
                st.rerun()
            if c2.button(tr("🔄 Renew"), key="lib_renew_go2", **STRETCH):
                ok, key, args, _ = lib.renew(racc, user["username"])
                (st.success if ok else st.error)(msg(key, args))
                if ok:
                    ss["lib_ver"] = ver + 1
            with st.expander(tr("⚠️ Mark this book as lost")):
                sure = st.checkbox(tr("I confirm the book is lost"), key=f"lib_lost_ok_{ver}")
                if st.button(tr("Mark as lost"), key="lib_lost_go", disabled=not sure):
                    charge = lib.mark_lost(racc, user["username"])
                    ss["lib_flash_r"] = (msg("lost", (charge,)), None)
                    ss["lib_ver"] = ver + 1
                    st.rerun()
        if "lib_flash_r" in ss:
            text, hold_for = ss.pop("lib_flash_r")
            st.success(text)
            if hold_for:
                st.warning(trf("📌 Reserved for {0} — keep this book aside.", hold_for))


# ------------------------------------------------------------------ members
def _members_tab(lib):
    members = lib.members()
    loans = lib.loans()
    c1, c2 = st.columns([3, 2])
    c1.metric(tr("Members"), len(members))
    if c2.button(tr("👥 Add all students of the class list as members"), **STRETCH):
        st.success(trf("{0} new member(s) added.", lib.import_members_from_roster()))
        st.rerun()
    if members:
        show_df(pd.DataFrame([{"Member ID": m["id"], "Name": m["name"], "Type": tr(LIB_MEMBER_TYPES.get(m["type"], m["type"])),
                               "Semester": m.get("semester", ""), "Books out": sum(1 for l in loans if l["member_id"] == m["id"] and not l.get("returned_on")),
                               "Unpaid fines": f"₹{lib.unpaid_fines(m['id'], loans):.2f}", "Status": tr("Active") if m.get("status", "active") == "active" else tr("Blocked")}
                              for m in members]))
        pick = st.selectbox(tr("Select member"), [m["id"] for m in members], key=f"lib_mem_{lang()}",
                            format_func=lambda i: f"{i} · {lib.get_member(i)['name']}")
        m = lib.get_member(pick)
        a, b, c = st.columns(3)
        blocked = m.get("status", "active") != "active"
        if a.button(tr("✅ Unblock") if blocked else tr("⛔ Block"), key="lib_block", **STRETCH):
            lib.save_member({**m, "status": "active" if blocked else "blocked"})
            st.rerun()
        ok = b.checkbox(tr("Confirm deletion"), key=f"lib_memdel_ok_{pick}")
        if c.button(tr("🗑️ Delete member"), key="lib_memdel", **STRETCH):
            if not ok:
                st.warning(tr("Tick **Confirm deletion** first."))
            elif not lib.delete_member(pick):
                st.error(tr("This member still has books issued."))
            else:
                st.rerun()
        hist = [l for l in loans if l["member_id"] == pick]
        if hist:
            show_df(pd.DataFrame([{"Accession No.": l["accession_no"], "Title": l["title"], "Issued": l["issued_on"], "Due date": l["due_on"],
                                   "Returned": l.get("returned_on", ""), "Fine": f"₹{float(l.get('fine') or 0):.2f}" if float(l.get("fine") or 0) else ""} for l in hist[:60]]))
    st.markdown(tr("#### ➕ Add a member"))
    with st.form("lib_addmem", clear_on_submit=True):
        a, b = st.columns(2)
        mid = a.text_input(tr("Member ID (roll number / staff ID)"))
        name = b.text_input(tr("Name"))
        c, d = st.columns(2)
        mtype = c.selectbox(tr("Member type"), list(LIB_MEMBER_TYPES), format_func=lambda t: tr(LIB_MEMBER_TYPES[t]))
        sem = d.text_input(tr("Semester / Designation (optional)"))
        go = st.form_submit_button(tr("Add member"), **STRETCH)
    if go:
        if not mid.strip() or not name.strip():
            st.error(tr("Enter a member ID and a name."))
        elif lib.get_member(mid):
            st.error(tr("A member with this ID already exists."))
        else:
            lib.save_member({"id": mid, "name": name.strip(), "type": mtype, "semester": sem.strip()})
            st.rerun()


# ------------------------------------------------------------------ overdue & fines
def _overdue_tab(lib):
    books = {b["accession_no"]: b for b in lib.books()}
    active = lib.active_loans()
    over = [l for l in active if _late_days(l) > 0]
    c1, c2, c3 = st.columns(3)
    c1.metric(tr("Books issued now"), len(active))
    c2.metric(tr("Overdue books"), len(over))
    pending = [l for l in lib.loans() if float(l.get("fine") or 0) > 0 and not l.get("fine_paid") and not l.get("fine_waived")]
    c3.metric(tr("Unpaid fines"), f"₹{sum(float(l['fine']) for l in pending):.2f}")
    st.markdown(tr("#### ⏰ Overdue books"))
    if over:
        df = pd.DataFrame([{"Accession No.": l["accession_no"], "Title": l["title"], "Member ID": l["member_id"], "Name": l["member_name"],
                            "Due date": l["due_on"], "Days late": _late_days(l), "Fine so far": f"₹{lib.fine_for(l, book=books.get(l['accession_no'])):.2f}"}
                           for l in sorted(over, key=lambda l: l["due_on"])])
        show_df(df)
        _csv(df, "overdue_books.csv", tr("📥 Download overdue list (CSV)"))
    else:
        st.success(tr("No overdue books 🎉"))
    st.markdown(tr("#### 💰 Unpaid fines"))
    if pending:
        show_df(pd.DataFrame([{"Loan": l["id"], "Member ID": l["member_id"], "Name": l["member_name"], "Title": l["title"], "Fine": f"₹{float(l['fine']):.2f}"} for l in pending]))
        pick = st.selectbox(tr("Select a fine"), [l["id"] for l in pending], key=f"lib_fine_{lang()}",
                            format_func=lambda i: next(f"{l['id']} · {l['member_name']} · ₹{float(l['fine']):.2f}" for l in pending if l["id"] == i))
        a, b = st.columns(2)
        if a.button(tr("💵 Mark as paid"), **STRETCH):
            lib.settle_fine(pick, "paid")
            st.rerun()
        if b.button(tr("🤝 Waive the fine"), **STRETCH):
            lib.settle_fine(pick, "waived")
            st.rerun()
    else:
        st.info(tr("No unpaid fines."))


# ------------------------------------------------------------------ reservations & requests
def _holds_tab(lib):
    st.markdown(tr("#### 📌 Reservations"))
    holds = [h for h in lib.holds() if h["status"] in ("waiting", "ready")]
    if holds:
        show_df(pd.DataFrame([{"Title": h["title"], "Member ID": h["member_id"], "Name": h["member_name"], "Placed": h["placed_on"],
                               "Status": tr("Ready (kept aside)") if h["status"] == "ready" else tr("Waiting"), "Keep until": h.get("ready_until", "")} for h in holds]))
        pick = st.selectbox(tr("Select a reservation"), [h["id"] for h in holds], key=f"lib_hold_{lang()}",
                            format_func=lambda i: next(f"{h['title']} · {h['member_name']}" for h in holds if h["id"] == i))
        if st.button(tr("Cancel this reservation"), **STRETCH):
            lib.cancel_hold(pick)
            st.rerun()
    else:
        st.info(tr("No active reservations."))
    st.markdown(tr("#### 📝 Book requests from readers"))
    reqs = lib.requests()
    if reqs:
        show_df(pd.DataFrame([{"Request": r["id"], "Title": r["title"], "Author(s)": r["author"], "Requested by": r["requested_by"], "Date": r["date"],
                               "Status": tr(r["status"]), "Remark": r.get("remark", "")} for r in reqs]))
        pick = st.selectbox(tr("Select a request"), [r["id"] for r in reqs], key=f"lib_req_{lang()}",
                            format_func=lambda i: next(f"{r['title']} · {r['requested_by']}" for r in reqs if r["id"] == i))
        a, b = st.columns(2)
        status = a.selectbox(tr("New status"), LIB_REQUEST_STATUSES, format_func=tr, key=f"lib_reqst_{lang()}")
        remark = b.text_input(tr("Remark (optional)"), key="lib_reqrem")
        if st.button(tr("💾 Update request"), **STRETCH):
            lib.update_request(pick, status, remark)
            st.rerun()
    else:
        st.info(tr("No requests yet."))


# ------------------------------------------------------------------ reports
def _reports_tab(lib):
    books, loans = catalogue_data(lib.dept, lib.version())
    all_loans = lib.loans()
    if not books:
        st.info(tr("The accession register is empty."))
        return
    groups, by_acc = group_titles(books, loans)
    states = [book_state(b, by_acc.get(b["accession_no"])) for b in books]
    c1, c2, c3, c4 = st.columns(4)
    c1.metric(tr("Titles"), len(groups))
    c2.metric(tr("Copies (accessions)"), len(books))
    c3.metric(tr("Available now"), states.count("Available"))
    c4.metric(tr("Issued now"), states.count("Issued"))
    c5, c6, c7, c8 = st.columns(4)
    c5.metric(tr("Lost"), states.count("Lost"))
    c6.metric(tr("Withdrawn"), states.count("Withdrawn"))
    c7.metric(tr("Total value of books"), f"₹{sum(float(b.get('price') or 0) for b in books if b.get('status', 'In library') != 'Withdrawn'):.2f}")
    c8.metric(tr("Fines collected"), f"₹{sum(float(l.get('fine') or 0) for l in all_loans if l.get('fine_paid')):.2f}")
    if all_loans:
        top = pd.Series([l["title"] for l in all_loans]).value_counts().head(10)
        st.markdown(tr("**Most borrowed books**"))
        st.bar_chart(top, color="#00e5ff")
        per_month = pd.Series([l["issued_on"][:7] for l in all_loans]).value_counts().sort_index()
        st.markdown(tr("**Books issued per month**"))
        st.bar_chart(per_month, color="#ff2e97")
    subj = pd.Series([b.get("subject") or "—" for b in books]).value_counts()
    st.markdown(tr("**Books by subject**"))
    st.bar_chart(subj, color="#ffd400")
    st.markdown(tr("#### 📥 Downloads"))
    reg = pd.DataFrame([{k: v for k, v in b.items() if k not in ("ebook",)} | {"state": s} for b, s in zip(books, states)])
    _csv(reg, f"{lib.slug}_accession_register.csv", tr("📥 Accession register (CSV)"))
    if all_loans:
        _csv(pd.DataFrame(all_loans), f"{lib.slug}_circulation_history.csv", tr("📥 Circulation history (CSV)"))


def render_library_desk(lib, user):
    banner(tr("🏛️ Library Desk"), trf("Department of {0} — issue, return, members, fines and reports", lib.dept))
    try:
        t1, t2, t3, t4, t5 = st.tabs([tr("🔁 Issue / Return"), tr("👥 Members"), tr("⏰ Overdue & Fines"), tr("📌 Reservations & Requests"), tr("📊 Reports")])
        with t1:
            _circulation_tab(lib, user)
        with t2:
            _members_tab(lib)
        with t3:
            _overdue_tab(lib)
        with t4:
            _holds_tab(lib)
        with t5:
            _reports_tab(lib)
    except StorageError as e:
        st.error(str(e))


# ======================================================================
# VIEWS/LIBSTOCK — Library stock (teachers / admin): accession register, add books & copies, bulk import, edit/withdraw, barcode labels, rules.
# ======================================================================
CSV_FIELDS = ["accession_no", "title", "subtitle", "authors", "edition", "volume", "publisher", "place", "year", "pages", "isbn", "class_no",
              "book_no", "subject", "keywords", "language", "resource_type", "source", "vendor", "price", "bill_no", "bill_date", "location",
              "condition", "copies", "remarks"]
TEMPLATE = ",".join(CSV_FIELDS) + "\n,Concepts of Physics,,H. C. Verma,2,1,Bharati Bhawan,Patna,2019,450,978-81-7709-187-5,530,VER,Physics,mechanics,English,Book,Purchase,ABC Books,420,B-101,2024-01-10,Shelf A1,Good,3,\n"
SYNONYMS = {"accession": "accession_no", "accession no": "accession_no", "acc no": "accession_no", "author": "authors", "author(s)": "authors",
            "class no": "class_no", "call no": "class_no", "ddc": "class_no", "book no": "book_no", "cost": "price", "copies": "copies",
            "no of copies": "copies", "date of accession": "date_accessioned", "type": "resource_type"}


def _num(text, default=0.0):
    try:
        return float(str(text).replace(",", "").replace("₹", "").strip())
    except ValueError:
        return default


# ------------------------------------------------------------------ the full book form (add + edit)
def _fields(k, b=None):
    """Draws every accession-register field; returns the values as a dict."""
    b = b or {}
    val = lambda key, d="": b.get(key, d)
    c1, c2 = st.columns(2)
    title = c1.text_input(tr("Title *"), value=val("title"), key=f"{k}_title")
    subtitle = c2.text_input(tr("Subtitle"), value=val("subtitle"), key=f"{k}_sub")
    c1, c2, c3 = st.columns([3, 1, 1])
    authors = c1.text_input(tr("Author(s) *"), value=val("authors"), key=f"{k}_auth")
    edition = c2.text_input(tr("Edition"), value=val("edition"), key=f"{k}_ed")
    volume = c3.text_input(tr("Volume"), value=val("volume"), key=f"{k}_vol")
    c1, c2, c3, c4 = st.columns([3, 2, 1, 1])
    publisher = c1.text_input(tr("Publisher"), value=val("publisher"), key=f"{k}_pub")
    place = c2.text_input(tr("Place of publication"), value=val("place"), key=f"{k}_place")
    year = c3.text_input(tr("Year"), value=str(val("year")), key=f"{k}_year")
    pages = c4.text_input(tr("Pages"), value=str(val("pages")), key=f"{k}_pages")
    c1, c2, c3 = st.columns(3)
    isbn = c1.text_input(tr("ISBN"), value=val("isbn"), key=f"{k}_isbn")
    class_no = c2.text_input(tr("Class No."), value=val("class_no"), key=f"{k}_cls", help=tr("Classification number, e.g. DDC 530"))
    book_no = c3.text_input(tr("Book No."), value=val("book_no"), key=f"{k}_bno")
    c1, c2 = st.columns(2)
    subject = c1.text_input(tr("Subject"), value=val("subject"), key=f"{k}_subj")
    keywords = c2.text_input(tr("Keywords"), value=val("keywords"), key=f"{k}_kw")
    c1, c2, c3 = st.columns(3)
    language = c1.selectbox(tr("Language"), LIB_LANGUAGES, index=LIB_LANGUAGES.index(val("language", "English")) if val("language", "English") in LIB_LANGUAGES else 0,
                            format_func=tr, key=f"{k}_lang")
    rtype = c2.selectbox(tr("Type"), LIB_RESOURCE_TYPES, index=LIB_RESOURCE_TYPES.index(val("resource_type", "Book")) if val("resource_type", "Book") in LIB_RESOURCE_TYPES else 0,
                         format_func=tr, key=f"{k}_rtype")
    source = c3.selectbox(tr("Source"), LIB_SOURCES, index=LIB_SOURCES.index(val("source", "Purchase")) if val("source", "Purchase") in LIB_SOURCES else 0,
                          format_func=tr, key=f"{k}_src")
    c1, c2, c3, c4 = st.columns(4)
    vendor = c1.text_input(tr("Vendor / Donor"), value=val("vendor"), key=f"{k}_vend")
    price = c2.number_input(tr("Price (₹)"), min_value=0.0, step=10.0, value=float(val("price", 0.0) or 0.0), format="%.2f", key=f"{k}_price")
    bill_no = c3.text_input(tr("Bill No."), value=val("bill_no"), key=f"{k}_bill")
    bill_date = c4.text_input(tr("Bill date (YYYY-MM-DD)"), value=val("bill_date"), key=f"{k}_bdate")
    c1, c2 = st.columns(2)
    location = c1.text_input(tr("Shelf / Location"), value=val("location"), key=f"{k}_loc")
    cond = c2.selectbox(tr("Condition"), LIB_CONDITIONS, index=LIB_CONDITIONS.index(val("condition", "Good")) if val("condition", "Good") in LIB_CONDITIONS else 0,
                        format_func=tr, key=f"{k}_cond")
    remarks = st.text_area(tr("Remarks"), value=val("remarks"), key=f"{k}_rem")
    return {"title": title.strip(), "subtitle": subtitle.strip(), "authors": authors.strip(), "edition": edition.strip(), "volume": volume.strip(),
            "publisher": publisher.strip(), "place": place.strip(), "year": year.strip(), "pages": pages.strip(), "isbn": isbn.strip(),
            "class_no": class_no.strip(), "book_no": book_no.strip(), "subject": subject.strip(), "keywords": keywords.strip(),
            "language": language, "resource_type": rtype, "source": source, "vendor": vendor.strip(), "price": float(price),
            "bill_no": bill_no.strip(), "bill_date": bill_date.strip(), "location": location.strip(), "condition": cond, "remarks": remarks.strip()}


# ------------------------------------------------------------------ add a book
def _add_tab(lib, user):
    ver = ss.setdefault("lstock_ver", 0)
    if "lstock_ok" in ss:
        st.success(ss.pop("lstock_ok"))
    st.caption(trf("Next accession number: **{0}**. Leave the accession box empty to use it.", lib.next_accession()))
    with st.form(f"lib_add_{ver}"):
        c1, c2, c3 = st.columns(3)
        acc = c1.text_input(tr("Accession No. (optional)"), key=f"la_acc_{ver}")
        acc_date = c2.date_input(tr("Date of accession"), value=now().date(), key=f"la_date_{ver}")
        copies = c3.number_input(tr("Number of copies"), min_value=1, max_value=100, value=1, step=1, key=f"la_n_{ver}")
        data = _fields(f"la{ver}")
        c1, c2 = st.columns([3, 1])
        ebook = c1.file_uploader(tr("Digital copy (PDF) — optional"), type=["pdf"], key=f"la_ebook_{ver}")
        allow = c2.checkbox(tr("Readers may download it"), value=False, key=f"la_allow_{ver}")
        go = st.form_submit_button(tr("💾 Save to the accession register"), type="primary", **STRETCH)
    if go:
        if not data["title"] or not data["authors"]:
            st.error(tr("Title and author are required."))
            return
        if ebook is not None and ebook.size > MAX_MATERIAL_MB * 1024 * 1024:
            st.error(trf("The digital copy is larger than {0} MB.", MAX_MATERIAL_MB))
            return
        try:
            first = lib.add_book({**data, "date_accessioned": str(acc_date), "created_by": user["username"],
                                  "copy_no": "1" if copies > 1 else ""}, acc=acc)
        except ValueError as e:
            st.error(trf("Accession number {0} already exists.", str(e)))
            return
        made = [first] + (lib.add_copies(first, int(copies) - 1) if copies > 1 else [])
        if ebook is not None:
            lib.save_ebook(first, ebook.name, ebook.getvalue(), allow)
        ss["lstock_ok"] = trf("Saved: {0}", ", ".join(made))
        ss["lstock_ver"] = ver + 1
        st.rerun()


# ------------------------------------------------------------------ bulk import
def _parse_csv(text):
    text = text.lstrip("\ufeff").strip()
    if not text:
        return []
    first = text.splitlines()[0]
    delim = max(",\t;", key=first.count) if any(d in first for d in ",\t;") else ","
    rows = list(csv.reader(io.StringIO(text), delimiter=delim))
    head = [SYNONYMS.get(h.strip().lower(), h.strip().lower().replace(" ", "_")) for h in rows[0]]
    return [dict(zip(head, [c.strip() for c in r])) for r in rows[1:] if any(c.strip() for c in r)]


def _import_tab(lib, user):
    st.caption(tr("Import an existing accession register. The first row must contain the column names (download the template)."))
    st.download_button(tr("📄 Download CSV template"), TEMPLATE.encode("utf-8"), file_name="library_import_template.csv", mime="text/csv", **STRETCH)
    up = st.file_uploader(tr("Upload the register (CSV)"), type=["csv", "txt"], key="lib_csv")
    if up is not None and st.button(tr("📥 Import books"), type="primary", **STRETCH):
        rows = _parse_csv(up.getvalue().decode("utf-8-sig", errors="replace"))
        if not rows:
            st.error(tr("No rows found. Check the first (header) row."))
            return
        added, skipped = 0, []
        with st.spinner(tr("Importing…")):
            for i, r in enumerate(rows[:2000], 2):
                if not r.get("title"):
                    skipped.append(f"row {i}: no title")
                    continue
                meta = {k: r.get(k, "") for k in CSV_FIELDS if k not in ("accession_no", "copies", "price")}
                meta.update(price=_num(r.get("price")), created_by=user["username"], language=r.get("language") or "English",
                            resource_type=r.get("resource_type") or "Book", source=r.get("source") or "Purchase",
                            condition=r.get("condition") or "Good", date_accessioned=r.get("date_accessioned") or str(now().date()))
                try:
                    first = lib.add_book(meta, acc=r.get("accession_no", ""))
                    n = max(1, int(_num(r.get("copies"), 1)))
                    if n > 1:
                        lib.add_copies(first, n - 1)
                    added += n
                except ValueError as e:
                    skipped.append(f"row {i}: {e} already exists")
        st.success(trf("Imported {0} accession(s).", added))
        if skipped:
            st.warning(trf("{0} row(s) skipped:", len(skipped)) + " " + "; ".join(skipped[:15]))


# ------------------------------------------------------------------ register (view / edit / withdraw)
def _register_tab(lib, user):
    books, loans = catalogue_data(lib.dept, lib.version())
    if not books:
        st.info(tr("The accession register is empty."))
        return
    _, by_acc = group_titles(books, loans)
    c1, c2, c3 = st.columns([3, 2, 2])
    q = c1.text_input(tr("Search the register"), key=f"lib_rq_{lang()}").strip().lower()
    st_filter = c2.selectbox(tr("Status"), ["", "Available", "Issued", "Lost", "Withdrawn", "Reference only"], key=f"lib_rs_{lang()}",
                             format_func=lambda x: tr("All") if not x else tr(x))
    show = [b for b in books if (not q or q in " ".join(str(v) for v in b.values()).lower()) and (not st_filter or book_state(b, by_acc.get(b["accession_no"])) == st_filter)]
    c3.metric(tr("Accessions shown"), len(show))
    show_df(pd.DataFrame([{"Accession No.": b["accession_no"], "Date": b.get("date_accessioned", ""), "Title": b["title"], "Author(s)": b.get("authors", ""),
                           "Edition": b.get("edition", ""), "Publisher": b.get("publisher", ""), "Year": b.get("year", ""), "Class No.": b.get("class_no", ""),
                           "Price": f"₹{float(b.get('price') or 0):.2f}", "Location": b.get("location", ""),
                           "Status": tr(book_state(b, by_acc.get(b["accession_no"])))} for b in show[:500]]))
    if not show:
        return
    pick = st.selectbox(tr("Select an accession to edit"), [b["accession_no"] for b in show[:500]], key=f"lib_edit_{lang()}",
                        format_func=lambda a: f"{a} · {lib.get_book(a)['title']}")
    b = lib.get_book(pick)
    st.markdown(trf("#### ✏️ Edit {0}", pick))
    with st.form(f"lib_edit_form_{pick}"):
        data = _fields(f"le_{pick}", b)
        c1, c2 = st.columns(2)
        status = c1.selectbox(tr("Book status"), LIB_BOOK_STATUSES, index=LIB_BOOK_STATUSES.index(b.get("status", "In library")), format_func=tr, key=f"le_st_{pick}")
        lendable = c2.checkbox(tr("Can be issued to readers"), value=b.get("lendable", True), key=f"le_len_{pick}")
        c1, c2 = st.columns([3, 1])
        ebook = c1.file_uploader(tr("Digital copy (PDF) — add or replace"), type=["pdf"], key=f"le_eb_{pick}")
        allow = c2.checkbox(tr("Readers may download it"), value=bool((b.get("ebook") or {}).get("download")), key=f"le_dl_{pick}")
        save = st.form_submit_button(tr("💾 Save changes"), type="primary", **STRETCH)
    if save:
        if not data["title"] or not data["authors"]:
            st.error(tr("Title and author are required."))
        else:
            lib.update_book(pick, {**data, "status": status, "lendable": lendable})
            if ebook is not None:
                lib.save_ebook(pick, ebook.name, ebook.getvalue(), allow)
            elif b.get("ebook"):
                lib.update_book(pick, {"ebook": {**b["ebook"], "download": allow}})
            st.success(tr("Saved."))
            st.rerun()
    a, c, d = st.columns(3)
    n = a.number_input(tr("Add more copies of this title"), min_value=1, max_value=50, value=1, key=f"le_nc_{pick}")
    if c.button(tr("➕ Add copies"), key=f"le_addc_{pick}", **STRETCH):
        st.success(trf("Added: {0}", ", ".join(lib.add_copies(pick, int(n)))))
        st.rerun()
    ok = d.checkbox(tr("Confirm deletion"), key=f"le_delok_{pick}")
    if d.button(tr("🗑️ Delete this accession"), key=f"le_del_{pick}", **STRETCH):
        if not ok:
            st.warning(tr("Tick **Confirm deletion** first."))
        elif lib.delete_book(pick):
            st.rerun()
        else:
            st.error(tr("This book has lending history, so it cannot be deleted. Set its status to Withdrawn instead."))


# ------------------------------------------------------------------ barcode labels
def build_labels_pdf(books, dept):
    from reportlab.graphics.barcode import code128
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.units import mm
    from reportlab.pdfgen import canvas
    buf = io.BytesIO()
    c = canvas.Canvas(buf, pagesize=A4)
    W, H = A4
    cols, rows, margin = 3, 8, 8 * mm
    lw, lh = (W - 2 * margin) / cols, (H - 2 * margin) / rows
    latin = lambda t: str(t).encode("latin-1", "replace").decode("latin-1")
    for i, b in enumerate(books):
        pos = i % (cols * rows)
        if i and pos == 0:
            c.showPage()
        x, y = margin + (pos % cols) * lw, H - margin - (pos // cols + 1) * lh
        c.setLineWidth(0.4)
        c.rect(x + 1.5 * mm, y + 1.5 * mm, lw - 3 * mm, lh - 3 * mm)
        c.setFont("Helvetica-Bold", 8)
        c.drawCentredString(x + lw / 2, y + lh - 7 * mm, latin(f"{INSTITUTION_NAME} - {dept}")[:46])
        bc = code128.Code128(b["accession_no"], barHeight=9 * mm, barWidth=0.32 * mm)
        bc.drawOn(c, x + (lw - bc.width) / 2, y + lh - 20 * mm)
        c.setFont("Helvetica-Bold", 11)
        c.drawCentredString(x + lw / 2, y + lh - 25 * mm, b["accession_no"])
        c.setFont("Helvetica", 9)
        c.drawCentredString(x + lw / 2, y + 4.5 * mm, latin(" ".join(filter(None, [b.get("class_no"), b.get("book_no")])) or "-")[:40])
    c.save()
    return buf.getvalue()


def _labels_tab(lib):
    books, _ = catalogue_data(lib.dept, lib.version())
    if not books:
        st.info(tr("The accession register is empty."))
        return
    st.caption(tr("Print barcode labels (24 per A4 page) to stick on the books. A barcode scanner types the accession number into the Library Desk."))
    accs = [b["accession_no"] for b in books]
    c1, c2 = st.columns(2)
    a = c1.selectbox(tr("From accession"), accs, key=f"lib_lf_{lang()}")
    z = c2.selectbox(tr("To accession"), accs, index=len(accs) - 1, key=f"lib_lt_{lang()}")
    i, j = sorted((accs.index(a), accs.index(z)))
    chosen = books[i:j + 1][:240]
    st.caption(trf("{0} label(s) will be printed.", len(chosen)))
    if st.button(tr("🏷️ Create the label sheet"), **STRETCH):
        ss["lib_labels"] = build_labels_pdf(chosen, lib.dept)
    if ss.get("lib_labels"):
        st.download_button(tr("⬇️ Download labels (PDF)"), ss["lib_labels"], file_name=f"{lib.slug}_labels.pdf", mime="application/pdf", **STRETCH)


# ------------------------------------------------------------------ lending rules
def _settings_tab(lib):
    s = lib.settings()
    with st.form("lib_settings"):
        st.markdown(tr("##### 📏 Lending rules"))
        cols = st.columns(3)
        loan, maxb = {}, {}
        for col, (t, label) in zip(cols, LIB_MEMBER_TYPES.items()):
            loan[t] = col.number_input(trf("Loan days — {0}", tr(label)), 1, 365, int(s["loan_days"].get(t, 14)), key=f"ls_ld_{t}")
            maxb[t] = col.number_input(trf("Max books — {0}", tr(label)), 1, 50, int(s["max_books"].get(t, 3)), key=f"ls_mb_{t}")
        c1, c2, c3, c4 = st.columns(4)
        fine = c1.number_input(tr("Fine per day (₹)"), 0.0, 1000.0, float(s["fine_per_day"]), step=0.5, format="%.2f", key="ls_fine")
        grace = c2.number_input(tr("Grace days"), 0, 30, int(s["grace_days"]), key="ls_grace")
        renew = c3.number_input(tr("Max renewals"), 0, 10, int(s["max_renewals"]), key="ls_ren")
        hold = c4.number_input(tr("Reservation kept (days)"), 1, 30, int(s["hold_days"]), key="ls_hold")
        cap = st.checkbox(tr("A fine never exceeds the price of the book"), value=bool(s["cap_fine_at_price"]), key="ls_cap")
        b1 = st.checkbox(tr("Do not issue to a member who has an overdue book"), value=bool(s["block_if_overdue"]), key="ls_b1")
        b2 = st.checkbox(tr("Do not issue to a member who has an unpaid fine"), value=bool(s["block_if_unpaid_fine"]), key="ls_b2")
        prefix = st.text_input(tr("Accession number prefix"), value=s.get("accession_prefix", ""), max_chars=8, key="ls_prefix",
                               help=tr("Empty = first three letters of the department, e.g. PHY"))
        go = st.form_submit_button(tr("💾 Save the rules"), type="primary", **STRETCH)
    if go:
        lib.save_settings({**s, "loan_days": loan, "max_books": maxb, "fine_per_day": float(fine), "grace_days": int(grace), "max_renewals": int(renew),
                           "hold_days": int(hold), "cap_fine_at_price": cap, "block_if_overdue": b1, "block_if_unpaid_fine": b2,
                           "accession_prefix": re.sub(r"[^A-Za-z0-9]", "", prefix).upper()})
        st.success(tr("Saved."))


def render_library_stock(lib, user):
    banner(tr("🗂️ Library Stock"), trf("Department of {0} — accession register, new books, labels and lending rules", lib.dept))
    try:
        t1, t2, t3, t4, t5 = st.tabs([tr("➕ Add a book"), tr("📥 Bulk import"), tr("🗂️ Accession register"), tr("🏷️ Labels"), tr("⚙️ Lending rules")])
        with t1:
            _add_tab(lib, user)
        with t2:
            _import_tab(lib, user)
        with t3:
            _register_tab(lib, user)
        with t4:
            _labels_tab(lib)
        with t5:
            _settings_tab(lib)
    except StorageError as e:
        st.error(str(e))


# ======================================================================
# VIEWS/BENGALI — Bengali writing helper for teachers: phonetic typing (English letters -> Bengali script) and optional online translation.
# ======================================================================
# ---------------------------------------------------------------------------- phonetic converter
# Capital letters are different sounds: T/D/N = retroflex ট/ড/ণ, O = ও/ো, I = ঈ, U = ঊ, S... see the cheat sheet below.
CONSONANTS = {
    "k": "ক", "kh": "খ", "g": "গ", "gh": "ঘ", "Ng": "ঙ", "c": "চ", "ch": "ছ", "chh": "ছ", "j": "জ", "jh": "ঝ", "NG": "ঞ",
    "T": "ট", "Th": "ঠ", "D": "ড", "Dh": "ঢ", "N": "ণ", "t": "ত", "th": "থ", "d": "দ", "dh": "ধ", "n": "ন",
    "p": "প", "ph": "ফ", "f": "ফ", "b": "ব", "bh": "ভ", "v": "ভ", "m": "ম", "z": "য", "y": "য়", "r": "র", "l": "ল",
    "sh": "শ", "Sh": "ষ", "s": "স", "h": "হ", "R": "ড়", "Rh": "ঢ়",
    "q": "ক", "kSh": "ক্ষ", "kkh": "ক্ষ", "GY": "জ্ঞ", "x": "ক্স",
}
SIGNS = {"ng": "ং", "::": "ঃ", "^": "ঁ", "``": "ৎ"}          # never join into a conjunct
VOWELS = {                                                     # token: (independent letter, vowel sign after a consonant)
    "a": ("আ", "া"), "i": ("ই", "ি"), "I": ("ঈ", "ী"), "u": ("উ", "ু"), "U": ("ঊ", "ূ"),
    "rri": ("ঋ", "ৃ"), "e": ("এ", "ে"), "oi": ("ঐ", "ৈ"), "OI": ("ঐ", "ৈ"), "O": ("ও", "ো"),
    "ou": ("ঔ", "ৌ"), "OU": ("ঔ", "ৌ"), "o": ("অ", ""),     # plain "o" is the inherent vowel: no sign after a consonant
}
DIGITS = str.maketrans("0123456789", "০১২৩৪৫৬৭৮৯")
_TOKENS = sorted(set(CONSONANTS) | set(SIGNS) | set(VOWELS), key=len, reverse=True)
_HASANTA = "্"


def to_bengali(text, digits=False, danda=True):
    """Phonetic Roman -> Bengali. Text inside {curly braces} is kept exactly as typed (for English words / formulas)."""
    out, i, n, after_consonant = [], 0, len(text), False
    while i < n:
        ch = text[i]
        if ch == "{":                                   # literal English segment
            j = text.find("}", i + 1)
            if j == -1:
                j = n
            out.append(text[i + 1:j])
            after_consonant, i = False, j + 1
            continue
        tok = next((t for t in _TOKENS if text.startswith(t, i)), None)
        if tok is None:
            if danda and ch == "." and (i + 1 >= n or text[i + 1].isspace()) and not (out and out[-1][-1:].isdigit()):
                out.append("।")
            else:
                out.append(ch.translate(DIGITS) if digits else ch)
            after_consonant, i = False, i + 1
            continue
        i += len(tok)
        if tok in SIGNS:
            out.append(SIGNS[tok]); after_consonant = False
        elif tok in VOWELS:
            indep, sign = VOWELS[tok]
            out.append(sign if after_consonant else indep); after_consonant = False
        else:                                           # consonant
            letter = CONSONANTS[tok]
            if after_consonant:
                out.append(_HASANTA)
                if tok == "y":                          # য-ফলা inside a conjunct: দ্য, ব্য ...
                    letter = "য"
            out.append(letter); after_consonant = True
    return "".join(out)


CHEAT_SHEET = """
| Type | Get | Type | Get | Type | Get |
|---|---|---|---|---|---|
| a | া / আ | i | ি / ই | I | ী / ঈ |
| u | ু / উ | U | ূ / ঊ | e | ে / এ |
| o | (silent) / অ | O | ো / ও | oi | ৈ / ঐ |
| ou | ৌ / ঔ | rri | ৃ / ঋ | ng | ং |
| k kh g gh | ক খ গ ঘ | Ng | ঙ | c ch (chh) j jh | চ ছ জ ঝ |
| T Th D Dh N | ট ঠ ড ঢ ণ | t th d dh n | ত থ দ ধ ন | p ph b bh m | প ফ ব ভ ম |
| z y r l | য য় র ল | sh Sh s h | শ ষ স হ | R Rh | ড় ঢ় |
| kSh / kkh | ক্ষ | GY | জ্ঞ | `` :: ^ | ৎ ঃ ঁ |
"""
EXAMPLES = "ami bhalObasi → আমি ভালোবাসি · bangla → বাংলা · proshno → প্রশ্ন · bidyaloy → বিদ্যালয় · uttor → উত্তর · tOmar nam ki? → তোমার নাম কি?"


# ---------------------------------------------------------------------------- online translation (optional)
def parse_translation(payload):
    """Joins the sentence pieces of a Google-Translate style response."""
    return "".join(seg[0] for seg in payload[0] if seg and seg[0]).strip()


@st.cache_data(ttl=3600, max_entries=50, show_spinner=False)
def translate_en_bn(text):
    r = requests.get("https://translate.googleapis.com/translate_a/single",
                     params={"client": "gtx", "sl": "en", "tl": "bn", "dt": "t", "q": text[:2000]}, timeout=12)
    r.raise_for_status()
    return parse_translation(r.json())


# ---------------------------------------------------------------------------- the helper panel
def _insert(target_key, text):
    cur = ss.get(target_key, "") or ""
    ss[target_key] = (cur + (" " if cur and not cur.endswith((" ", "\n")) else "") + text).strip()
    ss["bn_added"] = True


def _use_buttons(prefix, text, targets):
    """Choose a field of the 'Add question' form and append the Bengali text to it."""
    c1, c2 = st.columns([2, 1])
    key = c1.selectbox(tr("Put the Bengali text into"), list(targets), key=f"{prefix}_target_{lang()}_{'_'.join(targets)}",
                       format_func=lambda k: tr(targets[k]))
    c2.button(tr("➕ Add to this field"), key=f"{prefix}_add", on_click=_insert, args=(key, text), disabled=not text, **STRETCH)


def render_bengali_helper(targets):
    """targets: {session_state key of a form field: label}. Shown inside the Question Creator."""
    with st.expander(tr("🔤 Bengali writing helper — type in English letters, get Bengali")):
        if ss.pop("bn_added", False):
            st.success(tr("Added. Check the field in the form below."))
        t_type, t_tr = st.tabs([tr("⌨️ Phonetic typing"), tr("🌐 Translate English → Bengali")])
        with t_type:
            st.caption(tr("Type the Bengali words in English letters. Put English words or formulas in {curly braces} to keep them unchanged."))
            src = st.text_area(tr("Type here (English letters)"), key="bn_src", height=110,
                               placeholder="ami bhalObasi {Physics}. proshno 1: bidyut ki?")
            c1, c2 = st.columns(2)
            digits = c1.checkbox(tr("Write numbers in Bengali digits (০১২৩…)"), key="bn_digits")
            danda = c2.checkbox(tr("Turn a full stop into । "), value=True, key="bn_danda")
            result = to_bengali(src, digits=digits, danda=danda) if src.strip() else ""
            st.markdown(tr("**Bengali result** (press the copy icon, or use the button below):"))
            st.code(result or " ", language=None, wrap_lines=True) if hasattr(st, "code") else None
            _use_buttons("bnp", result, targets)
            with st.expander(tr("📋 Typing guide")):
                st.markdown(CHEAT_SHEET)
                st.caption(EXAMPLES)
        with t_tr:
            st.caption(tr("Machine translation by Google Translate. The English text is sent over the internet. "
                          "Always read and correct the result before using it."))
            eng = st.text_area(tr("English text"), key="bn_eng", height=110)
            if st.button(tr("🌐 Translate"), key="bn_translate", **STRETCH):
                if not eng.strip():
                    st.error(tr("Please type some English text first."))
                else:
                    try:
                        ss["bn_translated"] = translate_en_bn(eng.strip())
                    except Exception:  # network blocked, service changed, rate limit ...
                        ss.pop("bn_translated", None)
                        st.error(tr("The translation service could not be reached. Please use phonetic typing instead."))
            if ss.get("bn_translated"):
                st.code(ss["bn_translated"], language=None, wrap_lines=True)
                _use_buttons("bnt", ss["bn_translated"], targets)


# ---------------------------------------------------------------------------- math / formula helper (free: KaTeX built into Streamlit)
MATH_TEMPLATES = [
    ("Fraction", r"\frac{a}{b}"), ("Power (superscript)", r"x^{2}"), ("Subscript", r"x_{1}"), ("Square root", r"\sqrt{x}"),
    ("nth root", r"\sqrt[n]{x}"), ("Integral", r"\int_{0}^{\pi} \sin\theta \, d\theta"),
    ("Sum", r"\sum_{n=1}^{\infty} \frac{1}{n^{2}}"), ("Limit", r"\lim_{x \to 0} \frac{\sin x}{x}"),
    ("Derivative", r"\frac{dy}{dx}"), ("Partial derivative", r"\frac{\partial f}{\partial x}"),
    ("Vector", r"\vec{F} = m\vec{a}"), ("Dot and cross product", r"\vec{A}\cdot\vec{B}, \; \vec{A}\times\vec{B}"),
    ("Greek letters", r"\alpha \; \beta \; \gamma \; \theta \; \lambda \; \mu \; \pi \; \sigma \; \omega \; \Delta \; \Omega"),
    ("Signs", r"\leq \; \geq \; \neq \; \approx \; \pm \; \infty \; \rightarrow"),
    ("Degree and units", r"30^{\circ}\mathrm{C}, \; 5\,\mathrm{m/s^{2}}"),
    ("Matrix", r"\begin{pmatrix} a & b \\ c & d \end{pmatrix}"), ("Chemical formula", r"\mathrm{H_{2}SO_{4}}"),
]


def render_math_helper(targets):
    """Pick a template or type LaTeX; see it drawn instantly; add it to a field of the question form as $...$."""
    with st.expander(tr("🧮 Math & formula helper — type formulas and see them instantly (free)")):
        st.caption(tr("Write a formula between dollar signs, for example $\\frac{a}{b}$. Students then see a proper fraction. "
                      "Choose a template below, change it, and press Add."))
        names = [n for n, _ in MATH_TEMPLATES]
        idx = st.selectbox(tr("Template"), range(len(names)), key=f"mh_tpl_{lang()}", format_func=lambda i: tr(names[i]))
        formula = st.text_input(tr("Formula (LaTeX)"), value=MATH_TEMPLATES[idx][1], key=f"mh_formula_{idx}")
        if formula.strip():
            st.markdown(tr("**Preview:**"))
            st.latex(formula)
        _use_buttons("mh", f"${formula.strip()}$" if formula.strip() else "", targets)


# ======================================================================
# VIEWS/QIMPORT — Question import from PDF / scanned pages.
# ======================================================================
SCALE = 1.7                  # picture sharpness (1.0 = 72 dpi)
MAX_PAGES = 40
MARKER = re.compile(r"\s*(?:Q\.?\s*)?(\d{1,3})\s*[.)](?!\d)(?:\s|$)", re.I)
PICTURE_TEXT = "See the question picture below."


# ------------------------------------------------------------------------------------------ text mode helpers
def split_numbered(text):
    """Split extracted text into questions. A line starts a new question only if its number follows the previous one,
    so a fraction denominator like '2.' at the start of a line can no longer be mistaken for question 2."""
    blocks, cur, expect = [], None, None
    for line in text.splitlines():
        m = re.match(r"\s*(?:Q\.?\s*)?(\d{1,3})\s*[.)]\s+(\S.*)", line)
        if m and (expect is None or expect <= int(m.group(1)) <= expect + 2):
            if cur:
                blocks.append(cur)
            cur = {"n": m.group(1), "text": m.group(2)}
            expect = int(m.group(1)) + 1
        elif cur is not None:
            cur["text"] += "\n" + line
    if cur:
        blocks.append(cur)
    return [{"n": b["n"], "text": b["text"].strip()} for b in blocks if b["text"].strip()]


def garble_score(text):
    """How many characters look like broken maths (symbols, private-use glyphs, unreadable font codes)."""
    return len(re.findall(r"\(cid:\d+\)|\ufffd|[\u2190-\u21ff\u2200-\u22ff\u0370-\u03ff\u2070-\u209f\u00b2\u00b3\u00b9\ue000-\uf8ff]", text))


# ------------------------------------------------------------------------------------------ picture mode
class _Pages:
    """Pages of a PDF (or one picture) rendered one at a time, so a long paper never fills the memory."""

    def __init__(self, data, is_pdf):
        self.is_pdf, self.cache = is_pdf, {}
        if is_pdf:
            import pypdfium2 as pdfium
            self.pdf = pdfium.PdfDocument(data)
            self.n = min(len(self.pdf), MAX_PAGES)
        else:
            from PIL import Image
            self.img = Image.open(io.BytesIO(data)).convert("RGB")
            self.n = 1

    def image(self, i):
        if i not in self.cache:
            if len(self.cache) >= 3:
                self.cache.pop(next(iter(self.cache)))
            self.cache[i] = self.pdf[i].render(scale=SCALE).to_pil().convert("RGB") if self.is_pdf else self.img
        return self.cache[i]

    def height(self, i):
        return round(self.pdf[i].get_height() * SCALE) if self.is_pdf else self.img.height


def _accept(last, number):
    return number <= 5 if last is None else last < number <= last + 3


def _pdf_text_markers(data):
    """Question numbers found from the PDF's own text positions: [(page, top_px, number)]."""
    from pypdf import PdfReader
    out, last = [], None
    for pi, page in enumerate(PdfReader(io.BytesIO(data)).pages[:MAX_PAGES]):
        box = page.mediabox
        W, H, x0, y0 = float(box.width), float(box.height), float(box.left), float(box.bottom)
        found = []

        def visit(text, cm, tm, font_dict, font_size, _f=found, _x0=x0, _y0=y0, _w=W):
            m = MARKER.match(text)
            if not m:
                return
            x = cm[4] + tm[4] * cm[0] + tm[5] * cm[2] - _x0
            y = cm[5] + tm[4] * cm[1] + tm[5] * cm[3] - _y0
            if x <= 0.30 * _w:
                _f.append((y, int(m.group(1)), font_size or 11))
        page.extract_text(visitor_text=visit)
        for y, num, fs in sorted(found, key=lambda t: -t[0]):
            if _accept(last, num):
                out.append((pi, max(0.0, H - y - fs * 0.95) * SCALE, num))
                last = num
    return out


def _ocr_markers(pages):
    """Same, for scanned pages: Tesseract finds the numbers at the left margin."""
    import platform
    import pytesseract
    from pytesseract import Output
    if platform.system() == "Windows":
        pytesseract.pytesseract.tesseract_cmd = r"C:\\Program Files\\Tesseract-OCR\\tesseract.exe"
    out, last = [], None
    for pi in range(pages.n):
        img = pages.image(pi)
        d = pytesseract.image_to_data(img, output_type=Output.DICT)
        for text, left, top in sorted(zip(d["text"], d["left"], d["top"]), key=lambda t: t[2]):
            m = re.fullmatch(r"(?:Q\.?)?(\d{1,3})[.)]", text.strip())
            if m and left <= 0.30 * img.width and _accept(last, int(m.group(1))):
                out.append((pi, float(top), int(m.group(1))))
                last = int(m.group(1))
    return out


def _gap_start(img, y, window=140):
    """A clean horizontal cut just above a question number: the middle of the widest white band above it, so symbols that
    stick out above the line (limits of a sum, fraction bars...) stay with their own question."""
    import numpy as np
    y = int(min(max(y, 0), img.height - 1))
    if y <= 1:
        return 0
    lo = max(0, y - window)
    ink = (np.asarray(img.crop((0, lo, img.width, y + 1)).convert("L")) < 215).sum(axis=1)
    rows = np.where(ink == 0)[0]
    if rows.size == 0:
        return max(0, y - 14)
    runs = np.split(rows, np.where(np.diff(rows) != 1)[0] + 1)
    run = max(runs, key=lambda r: (len(r), r[0]))          # the widest white band belongs between two questions
    return lo + int((run[0] + run[-1]) // 2)


def _autocrop(img, pad=14):
    from PIL import Image, ImageChops
    diff = ImageChops.difference(img, Image.new("RGB", img.size, (255, 255, 255))).convert("L").point(lambda p: 255 if p > 18 else 0)
    box = diff.getbbox()
    if not box:
        return None
    l, t, r, b = box
    return img.crop((max(0, l - pad), max(0, t - pad), min(img.width, r + pad), min(img.height, b + pad)))


def import_pictures(data, filename):
    """Returns (items, note): items = [{"n": number, "png": bytes}], note = 'page' when numbering was not found."""
    from PIL import Image
    pages = _Pages(data, filename.lower().endswith(".pdf"))
    markers, note = [], ""
    try:
        markers = _pdf_text_markers(data) if pages.is_pdf else []
    except Exception:
        markers = []
    if not markers:
        try:
            markers = _ocr_markers(pages)
        except Exception:                       # Tesseract not installed: fall back to one picture per page
            markers = []
    if not markers:
        markers, note = [(i, 0.0, i + 1) for i in range(pages.n)], "page"
    starts = [_gap_start(pages.image(p), y) for p, y, _ in markers]
    items = []
    for idx, (p, y, num) in enumerate(markers):
        nxt, top, parts = (markers[idx + 1] if idx + 1 < len(markers) else None), starts[idx], []
        if nxt and nxt[0] == p:
            parts.append((p, top, max(top + 5, starts[idx + 1])))
        else:
            parts.append((p, top, pages.height(p)))
            if nxt:
                parts += [(pp, 0, pages.height(pp)) for pp in range(p + 1, nxt[0])]
                if nxt[1] > 0.15 * pages.height(nxt[0]):          # a thin strip on top is just a page header
                    parts.append((nxt[0], 0, max(5, starts[idx + 1])))
        strips = [pages.image(pp).crop((0, int(a), pages.image(pp).width, int(min(b, pages.height(pp))))) for pp, a, b in parts if b > a]
        if not strips:
            continue
        canvas = Image.new("RGB", (max(s.width for s in strips), sum(s.height for s in strips)), (255, 255, 255))
        yy = 0
        for s in strips:
            canvas.paste(s, (0, yy))
            yy += s.height
        canvas = _autocrop(canvas)
        if canvas is None or canvas.height < 30:
            continue
        buf = io.BytesIO()
        canvas.save(buf, format="PNG", optimize=True)
        items.append({"n": num, "png": buf.getvalue()})
    return items, note


def to_png(data):
    """Any uploaded picture -> clean PNG bytes (None if it is not a readable image)."""
    try:
        from PIL import Image
        img = Image.open(io.BytesIO(data)).convert("RGB")
        buf = io.BytesIO()
        img.save(buf, format="PNG", optimize=True)
        return buf.getvalue()
    except Exception:
        return None


# ------------------------------------------------------------------------------------------ the page section
def _import_pictures(store, up, marks, qtype):
    if up is not None and st.button(tr("🔎 Find the questions"), type="primary", **STRETCH):
        with st.spinner(tr("Cutting the questions out of the paper…")):
            try:
                items, note = import_pictures(up.getvalue(), up.name)
            except Exception as e:  # noqa: BLE001
                st.error(trf("Import error: {0}", e))
                return
        for k in [k for k in ss if k.startswith(("pic_inc_", "pic_no_"))]:
            del ss[k]
        ss["pic_items"] = {"name": up.name, "items": items, "note": note}
    found = ss.get("pic_items")
    if not found:
        return
    items = found["items"]
    if not items:
        st.error(tr("No questions could be found in this file."))
        return
    st.success(trf("Found {0} question(s) in {1}. Untick any you do not want and check the numbers.", len(items), found["name"]))
    if found["note"] == "page":
        st.info(tr("Question numbers were not detected, so each page became one question."))
    for i, it in enumerate(items):
        a, b = st.columns([1, 5])
        a.checkbox(tr("Include"), value=True, key=f"pic_inc_{i}")
        a.text_input(tr("Question No."), value=str(it["n"]), key=f"pic_no_{i}")
        b.image(it["png"])
    if st.button(tr("💾 Save the selected questions"), type="primary", key="pic_save", **STRETCH):
        added = 0
        for i, it in enumerate(items):
            if not ss.get(f"pic_inc_{i}", True):
                continue
            store.add_question({"number": store.free_number((ss.get(f"pic_no_{i}") or str(it["n"])).strip()), "identifier": "",
                                "type": qtype, "question": PICTURE_TEXT, "image": store.save_qimage(it["png"]), "options": [],
                                "answer": "Faculty review guideline.", "max_marks": float(marks)})
            added += 1
        ss.pop("pic_items", None)
        ss["form_success"] = f"Imported {added} questions ({marks:.1f} marks each) — review their numbers and marks below."
        st.rerun()


def _import_text(store, up, marks, qtype):
    try:
        import pypdf
        import pytesseract
        import platform
        from pdf2image import convert_from_bytes
        from PIL import Image
    except ImportError as e:
        st.error(trf("Importer needs extra packages: {0}. See requirements.txt.", e))
        return
    if up is None:
        return
    if platform.system() == "Windows":
        pytesseract.pytesseract.tesseract_cmd = r"C:\\Program Files\\Tesseract-OCR\\tesseract.exe"
    data = up.getvalue()
    if up.name.lower().endswith(".pdf"):                 # early warning, before anything is saved
        try:
            sample = "".join((p.extract_text() or "") for p in pypdf.PdfReader(io.BytesIO(data)).pages[:3])
            if garble_score(sample) >= 3:
                st.warning(tr("⚠️ This PDF seems to contain formulas or special symbols. As text they will break — "
                              "please choose **As pictures** above."))
        except Exception:
            pass
    if not st.button(tr("🚀 Process & Import Questions"), **STRETCH):
        return
    with st.spinner(tr("Extracting and structuring text…")):
        try:
            text = ""
            if up.name.lower().endswith(".pdf"):
                for page in pypdf.PdfReader(io.BytesIO(data)).pages:
                    text += (page.extract_text() or "") + "\n"
                if not text.strip():
                    text = "\n".join(pytesseract.image_to_string(img) for img in convert_from_bytes(data))
            else:
                text = pytesseract.image_to_string(Image.open(io.BytesIO(data)))
            if not text.strip():
                st.error(tr("OCR could not extract readable text."))
                return
            blocks = split_numbered(text) or [{"n": None, "text": text.strip()}]
            for b in blocks:
                store.add_question({"number": store.free_number(b["n"]), "identifier": "", "type": qtype, "question": b["text"],
                                    "options": [], "answer": "Faculty review guideline.", "max_marks": float(marks)})
            ss["form_success"] = f"Imported {len(blocks)} questions ({marks:.1f} marks each) — review their numbers and marks below."
            if garble_score(text) >= 3:
                ss["form_warn"] = "Some formulas may have been read incorrectly. Check each question, or re-import this paper As pictures."
            st.rerun()
        except Exception as e:  # noqa: BLE001
            st.error(trf("Import error: {0}", e))


def render_import_section(store):
    st.markdown(tr("#### 📄 Smart PDF / Scanned Image Importer"))
    st.info(tr("Papers with formulas, fractions or diagrams cannot be turned into clean text by any free tool. "
               "Choose **As pictures**: each question is cut out of the paper exactly as it looks, so no formula can break. "
               "(You can still type a text version of any question afterwards.)"))
    up = st.file_uploader(tr("Upload Question Paper"), type=DOC_EXTS, key="import_file")
    mode = st.radio(tr("How should the questions be imported?"), ["pictures", "text"], horizontal=True, key=f"imp_mode_{lang()}",
                    format_func=lambda m: tr("🖼️ As pictures (best for formulas and diagrams)") if m == "pictures" else tr("📝 As text (plain questions only)"))
    c1, c2 = st.columns(2)
    marks = c1.number_input(tr("Marks per imported question"), 0.5, 100.0, 5.0, 0.5, format="%.1f")
    qtype = c2.selectbox(tr("Import as type"), ["long", "short", "code"], format_func=lambda c: tr(QUESTION_TYPES[c]))
    if mode == "pictures":
        _import_pictures(store, up, marks, qtype)
    else:
        _import_text(store, up, marks, qtype)


# ======================================================================
# VIEWS/CREATOR — Teacher question creator: numbering, identifiers, weightage, manager and OCR importer.
# ======================================================================
def _flash():
    if "form_success" in ss:
        st.success(tr(ss.pop("form_success")))
    if "form_warn" in ss:
        st.warning(tr(ss.pop("form_warn")))


def _add_section(store):
    st.markdown(tr("#### ➕ Add New Question"))
    ver = ss.setdefault("new_q_ver", 0)
    k = lambda name: f"{name}_{ver}"

    cur_type = ss.get(k("ntype") + "_" + lang(), "mcq")
    targets = {k("nprompt"): "Question prompt"}
    if cur_type == "mcq":
        targets.update({k("oa"): "Option A", k("ob"): "Option B", k("oc"): "Option C", k("od"): "Option D"})
    else:
        targets[k("nans")] = "Model answer / evaluation guidelines"
    render_bengali_helper(targets)
    render_math_helper(targets)

    qtype = st.selectbox(tr("Question Type"), list(QUESTION_TYPES), key=k("ntype") + "_" + lang(),
                         format_func=lambda c: tr(QUESTION_TYPES[c]))

    c1, c2, c3 = st.columns([1, 2, 1])
    number = c1.text_input(tr("Question No."), value=store.free_number(), key=k("nnum"),
                           help=tr("Printed on the paper and report card, e.g. 1, 2a, Q3"))
    identifier = c2.text_input(tr("Identifier / Topic tag (optional)"), placeholder=tr("e.g. Unit 2 – Kinematics · CO3"), key=k("nid"))
    marks = c3.number_input(tr("Max Marks"), min_value=0.5, max_value=100.0, step=0.5, format="%.1f",
                            value=DEFAULT_MARKS[qtype], key=k(f"nmarks_{qtype}"))

    prompt = st.text_area(tr("Question Prompt"), placeholder=tr("Enter question text…"), key=k("nprompt"))
    pic = st.file_uploader(tr("Question picture (optional) — for formulas, graphs or diagrams"), type=["png", "jpg", "jpeg"], key=k("npic"))
    options, answer = [], ""
    if qtype == "mcq":
        a, b = st.columns(2)
        raw = [a.text_input(tr("Option A"), key=k("oa")), b.text_input(tr("Option B"), key=k("ob")),
               a.text_input(tr("Option C"), key=k("oc")), b.text_input(tr("Option D"), key=k("od"))]
        options = [o.strip() for o in raw if o.strip()]
        if options:
            answer = st.selectbox(tr("Correct Option"), options, key=k("ocorrect"))
        else:
            st.info(tr("💡 Type at least 2 options above to activate the correct-option selector."))
    elif qtype == "code":
        answer = st.text_area(tr("Reference solution / marking rubric"), key=k("nans"),
                              placeholder=tr("Expected logic, test cases, rubric…"))
    else:
        answer = st.text_area(tr("Model answer / evaluation guidelines"), key=k("nans"))

    if st.button(tr("💾 Save Question to Bank"), type="primary", **STRETCH):
        png = to_png(pic.getvalue()) if pic is not None else None
        if not prompt.strip() and png is None:
            st.error(tr("Question prompt cannot be empty."))
        elif pic is not None and png is None:
            st.error(tr("That picture could not be read. Please upload a PNG or JPG."))
        elif not number.strip():
            st.error(tr("Please give the question a number / identifier."))
        elif store.number_exists(number):
            st.error(trf("Question number **{0}** is already used in this department.", number.strip()))
        elif qtype == "mcq" and len(options) < 2:
            st.error(tr("MCQs require at least 2 options."))
        else:
            store.add_question({
                "number": number.strip(), "identifier": identifier.strip(), "type": qtype,
                "question": prompt.strip() or PICTURE_TEXT, "options": options if qtype == "mcq" else [],
                "answer": answer.strip(), "max_marks": float(marks),
                "image": store.save_qimage(png) if png else "",
            })
            ss["form_success"] = f"Saved Question {number.strip()} ({marks:.1f} marks)."
            ss["new_q_ver"] = ver + 1
            st.rerun()


def _bank_overview(store):
    qs = store.questions()
    st.markdown(tr("#### 📚 Question Bank"))
    if not qs:
        st.info(tr("No questions yet — add the first one above."))
        return qs
    c1, c2, c3 = st.columns(3)
    c1.metric(tr("Questions"), len(qs))
    c2.metric(tr("Total Marks"), f"{sum(q['max_marks'] for q in qs):.1f}")
    c3.metric(tr("MCQs"), sum(q["type"] == "mcq" for q in qs))
    df = pd.DataFrame([{
        "No.": q["number"], "Identifier": q["identifier"], "Type": q["type"].upper(),
        "Marks": f"{q['max_marks']:.1f}", "Question": q["question"][:90] + ("…" if len(q["question"]) > 90 else ""),
    } for q in qs])
    show_df(df)
    return qs


def _edit_section(store, qs):
    if not qs:
        return
    st.markdown(tr("#### ✏️ Modify or Remove a Question"))
    st.caption(tr("Edits never change submissions already made — each submission keeps its own copy of the paper."))
    st.caption(tr("💡 To write in Bengali, use the 🔤 Bengali writing helper above, copy the result and paste it here."))
    labels = {f"Q{q['number']} · {q['question'][:50]}…": q["id"] for q in qs}
    sel = st.selectbox(tr("Select question"), list(labels), key="edit_sel")
    q = next(x for x in qs if x["id"] == labels[sel])
    with st.form(f"edit_form_{q['id']}"):
        c1, c2, c3 = st.columns([1, 2, 1])
        number = c1.text_input(tr("Question No."), value=q["number"])
        identifier = c2.text_input(tr("Identifier / Topic"), value=q["identifier"])
        marks = c3.number_input(tr("Max Marks"), min_value=0.5, max_value=100.0, step=0.5, format="%.1f", value=float(q["max_marks"]))
        prompt = st.text_area(tr("Prompt"), value=q["question"])
        if q.get("image"):
            show_question_image(store, q)
        new_pic = st.file_uploader(tr("Add or replace the question picture (optional)"), type=["png", "jpg", "jpeg"], key=f"edit_pic_{q['id']}")
        drop_pic = st.checkbox(tr("Remove the current picture"), key=f"edit_droppic_{q['id']}") if q.get("image") else False
        opts_text = None
        if q["type"] == "mcq":
            opts_text = st.text_area(tr("Options (one per line)"), value="\n".join(q["options"]))
        answer = st.text_area(tr("Correct option / model answer / rubric"), value=q["answer"])
        col_a, col_b = st.columns(2)
        upd = col_a.form_submit_button(tr("🔄 Update"), **STRETCH)
        confirm_del = col_b.checkbox(tr("Confirm deletion"))
        dele = col_b.form_submit_button(tr("🗑️ Delete"), **STRETCH)

    if upd:
        options = [o.strip() for o in opts_text.splitlines() if o.strip()] if opts_text is not None else q["options"]
        png = to_png(new_pic.getvalue()) if new_pic is not None else None
        has_pic = bool(png) or (bool(q.get("image")) and not drop_pic)
        if new_pic is not None and png is None:
            st.error(tr("That picture could not be read. Please upload a PNG or JPG."))
        elif (not prompt.strip() and not has_pic) or not number.strip():
            st.error(tr("Number and prompt are required."))
        elif store.number_exists(number, exclude_id=q["id"]):
            st.error(tr("That question number is already used."))
        elif q["type"] == "mcq" and (len(options) < 2 or answer.strip() not in options):
            st.error(tr("MCQ needs ≥2 options and the answer must exactly match one of them."))
        else:
            data = [dict(x) for x in store.raw_questions()]
            for x in data:
                if x["id"] == q["id"]:
                    x.update(number=number.strip(), identifier=identifier.strip(), max_marks=float(marks),
                             question=prompt.strip() or PICTURE_TEXT, answer=answer.strip(), options=options)
                    if png:
                        x["image"] = store.save_qimage(png)
                    elif drop_pic:
                        x["image"] = ""
            store.save_questions(data)
            ss["form_success"] = f"Updated Question {number.strip()}."
            st.rerun()
    if dele:
        if confirm_del:
            store.save_questions([x for x in store.raw_questions() if x["id"] != q["id"]])
            ss["form_success"] = f"Deleted Question {q['number']}."
            st.rerun()
        else:
            st.warning(tr("Tick **Confirm deletion** first."))


def render_creator(store):
    banner(tr("✍️ Question Creator Studio"), trf("{0} — numbering, weightage, editing and import", store.dept))
    _flash()
    _add_section(store)
    st.markdown("---")
    qs = _bank_overview(store)
    st.markdown("---")
    _edit_section(store, qs)
    st.markdown("---")
    render_import_section(store)


# ======================================================================
# VIEWS/EVALUATION — Teacher evaluation & marking dashboard + report-card finalisation.
# ======================================================================
STATUS = {"submitted": "PENDING ⏳", "in_review": "IN REVIEW ✏️", "finalized": "FINALISED ✅"}


def _show_files(store, sub, qid, files):
    for slot, f in files.items():
        data = store.read_upload(f.get("path", ""))
        label = "Code file" if slot == "code_file" else "Document / image"
        st.markdown(f"📎 **{label}:** `{f['name']}`")
        if data is None:
            st.warning(tr("File is missing in storage."))
            continue
        low = f["name"].lower()
        if low.endswith((".png", ".jpg", ".jpeg")):
            try:
                st.image(data, width=520)
            except Exception:  # corrupt / unreadable image
                st.warning(tr("Preview not available — use the download button."))
        elif low.endswith((".py", ".txt")):
            st.code(data.decode("utf-8", errors="replace")[:20000], language="python")
        st.download_button(trf("📥 Download {0}", f['name']), data, file_name=f["name"],
                           key=f"dl_{sub['submission_id']}_{qid}_{slot}")


def _answer_block(store, sub, q):
    a = sub["answers"].get(str(q["id"]), {})
    if q["type"] == "mcq":
        ok = a.get("choice") == q["answer"]
        key = q["answer"]
        if ok:
            st.success(trf("Student choice: **{0}** — Correct ✅", a.get('choice')))
        else:
            st.error(trf("Student choice: **{0}** — Incorrect ❌ · Key: **{1}**", a.get('choice'), key))
        return
    if a.get("text", "").strip():
        st.info(trf("**Typed answer**\n\n{0}", a['text']))
    if a.get("code", "").strip():
        st.markdown(tr("**Submitted code (never executed):**"))
        st.code(a["code"], language="python")
    if not a.get("files") and not a.get("text", "").strip() and not a.get("code", "").strip():
        st.warning(tr("No answer provided."))
    _show_files(store, sub, q["id"], a.get("files", {}))
    st.caption(trf("Model key / rubric: {0}", q['answer'] or '—'))


def _collect_marks(sub):
    marks = dict(sub.get("marks", {}))
    remarks = dict(sub.get("remarks", {}))
    sid = sub["submission_id"]
    for q in sub["paper"]:
        if q["type"] == "mcq":
            continue
        qid = str(q["id"])
        marks[qid] = float(ss.get(f"mark_{sid}_{qid}", marks.get(qid, 0.0)))
        remarks[qid] = ss.get(f"remark_{sid}_{qid}", remarks.get(qid, ""))
    return marks, remarks, ss.get(f"feedback_{sid}", sub.get("overall_feedback", ""))


def _save(store, sub, finalize, user):
    marks, remarks, feedback = _collect_marks(sub)
    updates = {"marks": marks, "remarks": remarks, "overall_feedback": feedback, "status": "in_review"}
    if finalize:
        updates.update(status="finalized", evaluated_by=user["username"], evaluated_at=now_str())
    new = store.update_submission(sub["submission_id"], updates)
    if finalize:
        audit("evaluation_finalized", user["username"], f"{store.dept}/{sub['submission_id']}")
        try:
            store.save_report(sub["submission_id"], build_report_pdf(new, store.dept))
            ss["form_success"] = f"✅ Finalised {sub['submission_id']} — report card generated."
        except ImportError:
            ss["form_success"] = "Finalised, but PDF support (reportlab) is not installed — run: pip install reportlab"
    else:
        ss["form_success"] = f"Progress saved for {sub['submission_id']}."
    st.rerun()


def render_evaluation(store, user):
    banner(tr("👨‍🏫 Evaluation & Marking Dashboard"), trf("{0} — review code and scripts, award marks, issue report cards", store.dept))
    if "form_success" in ss:
        st.success(tr(ss.pop("form_success")))

    subs = store.submissions()
    if not subs:
        st.info(tr("No student submissions yet."))
        return
    test_titles = {}
    for s in subs:
        test_titles[s.get("test_id") or "-"] = s.get("test_title") or "—"
    if len(test_titles) > 1:
        tsel = st.selectbox(tr("Test"), ["all"] + list(test_titles), key=f"ev_test_{lang()}",
                            format_func=lambda i: tr("All tests") if i == "all" else test_titles[i])
        if tsel != "all":
            subs = [s for s in subs if (s.get("test_id") or "-") == tsel]
    counts = {k: sum(s["status"] == k for s in subs) for k in STATUS}
    c1, c2, c3 = st.columns(3)
    c1.metric(tr("Pending"), counts["submitted"])
    c2.metric(tr("In review"), counts["in_review"])
    c3.metric(tr("Finalised"), counts["finalized"])

    flt = st.radio(tr("Show"), ["All", "Pending", "In review", "Finalised"], horizontal=True, format_func=tr)
    want = {"All": None, "Pending": "submitted", "In review": "in_review", "Finalised": "finalized"}[flt]
    shown = [s for s in subs if want is None or s["status"] == want]
    if not shown:
        st.info(tr("Nothing in this category."))
        return
    labels = {f"{s['submission_id']} — {s['student_name']} (Roll {s['roll_no']}) [{tr(STATUS[s['status']])}]"
              + (f" · {s['test_title']}" if s.get("test_title") else "") + (" ⚠️" if s.get("late") else ""): s["submission_id"]
              for s in shown}
    sid = labels[st.selectbox(tr("Select submission"), list(labels))]
    sub = store.get_submission(sid)
    finalized = sub["status"] == "finalized"

    st.markdown(trf("### {0} · Roll {1} · `{2}`", sub['student_name'], sub['roll_no'], sid))
    st.caption(trf("Submitted {0}", sub['timestamp']))
    if sub.get("test_title"):
        st.caption(trf("Assessment: {0}", sub["test_title"]))
    if sub.get("late"):
        st.warning(tr("⚠️ Late submission — it arrived after the deadline."))
    if sub.get("auto_submitted"):
        st.info(tr("⏰ Auto-submitted when the time limit ended."))
    live_marks = _collect_marks(sub)[0] if not finalized else sub["marks"]
    t = totals({**sub, "marks": live_marks})
    m1, m2, m3, m4 = st.columns(4)
    m1.metric(tr("Marks"), f"{t['obtained']:.1f} / {t['max']:.1f}")
    m2.metric(tr("Percentage"), f"{t['percent']:.1f}%")
    m3.metric(tr("Grade"), t["grade"])
    m4.metric(tr("Result"), tr("PASS") if t["passed"] else tr("FAIL"))
    st.markdown("---")

    for q in sub["paper"]:
        qid = str(q["id"])
        with st.expander(trf("Q{0} · {1:.1f} marks · {2}", q["number"], q["max_marks"], q["type"].upper())
                         + (f" · {q['identifier']}" if q.get("identifier") else ""), expanded=True):
            st.markdown(f"**{q['question']}**")
            show_question_image(store, q)
            _answer_block(store, sub, q)
            if q["type"] == "mcq":
                st.caption(trf("Auto-awarded: {0:.1f} / {1:.1f}", sub['marks'].get(qid, 0), q['max_marks']))
            elif finalized:
                st.markdown(trf("**Awarded:** {0:.1f} / {1:.1f}  \n**Remark:** {2}", sub['marks'].get(qid, 0), q['max_marks'], sub.get('remarks', {}).get(qid) or '—'))
            else:
                a, b = st.columns([1, 3])
                a.number_input(trf("Marks (max {0:.1f})", q['max_marks']), 0.0, float(q["max_marks"]), step=0.5, format="%.1f",
                               value=min(float(sub["marks"].get(qid, 0.0)), float(q["max_marks"])),
                               key=f"mark_{sid}_{qid}")
                b.text_input(tr("Faculty remark"), value=sub.get("remarks", {}).get(qid, ""),
                             placeholder=tr("e.g. Correct logic, missing edge-case handling"), key=f"remark_{sid}_{qid}")

    if finalized:
        st.markdown(trf("**Overall feedback:** {0}", sub.get('overall_feedback') or '—'))
        st.caption(trf("Finalised by {0} on {1}", sub.get('evaluated_by'), sub.get('evaluated_at')))
        _report_download(store, sub)
        if st.button(tr("🔓 Re-open for editing"), **STRETCH):
            store.update_submission(sid, {"status": "in_review"})
            audit("evaluation_reopened", user["username"], f"{store.dept}/{sid}")
            st.rerun()
    else:
        st.text_area(tr("Overall feedback for the student"), value=sub.get("overall_feedback", ""), key=f"feedback_{sid}")
        b1, b2 = st.columns(2)
        if b1.button(tr("💾 Save Progress"), **STRETCH):
            _save(store, sub, False, user)
        if b2.button(tr("✅ Finalise & Generate Report Card"), type="primary", **STRETCH):
            _save(store, sub, True, user)

    with st.expander(tr("⚠️ Danger zone")):
        ok = st.checkbox(tr("I understand this permanently deletes the submission and its files"), key=f"del_ok_{sid}")
        if st.button(tr("🗑️ Delete submission"), disabled=not ok, key=f"del_{sid}"):
            store.delete_submission(sid)
            audit("submission_deleted", user["username"], f"{store.dept}/{sid}")
            st.rerun()


def _report_download(store, sub):
    st.download_button(tr("🖨️ Printable report card — English + বাংলা (HTML)"), build_report_html(sub, store.dept).encode("utf-8"),
                       file_name=f"ReportCard_{sub['submission_id']}.html", mime="text/html", key=f"rch_{sub['submission_id']}", **STRETCH)
    try:
        data = store.load_report(sub["submission_id"]) or build_report_pdf(sub, store.dept)
        st.download_button(tr("📄 Download Report Card (PDF)"), data, file_name=f"ReportCard_{sub['submission_id']}.pdf",
                           mime="application/pdf", key=f"rc_{sub['submission_id']}", **STRETCH)
    except ImportError:
        st.error(tr("Install reportlab to generate PDFs: pip install reportlab"))


# ======================================================================
# VIEWS/ANALYTICS — Performance analytics dashboard (finalised evaluations only).
# ======================================================================
GRADES = [g for _, g, _ in GRADE_SCALE]


def _results_frame(subs):
    rows = []
    for s in subs:
        if s["status"] != "finalized":
            continue
        t = totals(s)
        rows.append({
            "Submission": s["submission_id"], "Roll": s["roll_no"], "Student": s["student_name"],
            "Marks": round(t["obtained"], 1), "Max": round(t["max"], 1), "Percent": round(t["percent"], 1), "Grade": t["grade"],
            "Result": "PASS" if t["passed"] else "FAIL", "Date": s["timestamp"][:10], "Test": s.get("test_title") or "—",
        })
    return pd.DataFrame(rows)


def _question_frame(subs):
    rows = []
    for s in subs:
        if s["status"] != "finalized":
            continue
        for q in s["paper"]:
            got = max(0.0, min(float(s["marks"].get(str(q["id"]), 0) or 0), float(q["max_marks"])))
            rows.append({"Q": f"Q{q['number']}", "Type": q["type"], "pct": got / float(q["max_marks"]) * 100})
    return pd.DataFrame(rows)


def _kpis(df, total_subs):
    c1, c2, c3, c4, c5 = st.columns(5)
    c1.metric(tr("Submissions"), total_subs)
    c2.metric(tr("Evaluated"), len(df))
    c3.metric(tr("Average"), f"{df['Percent'].mean():.1f}%")
    c4.metric(tr("Highest"), f"{df['Percent'].max():.1f}%")
    c5.metric(tr("Pass rate"), f"{(df['Result'] == 'PASS').mean() * 100:.0f}%")


def _department_view(store):
    subs = store.submissions()
    if not subs:
        st.info(tr("No submissions in this department yet."))
        return
    df_all = _results_frame(subs)
    titles = {}
    for s in subs:
        titles[s.get("test_id") or "-"] = s.get("test_title") or "—"
    if len(titles) > 1:
        tsel = st.selectbox(tr("Test"), ["all"] + list(titles), key=f"an_test_{lang()}",
                            format_func=lambda i: tr("All tests") if i == "all" else titles[i])
        if tsel != "all":
            subs = [s for s in subs if (s.get("test_id") or "-") == tsel]
    df = _results_frame(subs)
    st.markdown(tr("##### 🧭 Evaluation progress"))
    done = len(df)
    st.progress(done / len(subs), text=trf("{0} of {1} submissions finalised", done, len(subs)))
    if df.empty:
        st.info(tr("Analytics appear once at least one evaluation is finalised."))
        return
    _kpis(df, len(subs))

    t_dist, t_q, t_students, t_cmp = st.tabs([tr("📈 Score Distribution"), tr("🧩 Question Analysis"), tr("🏅 Student Records"), tr("📉 Test Comparison")])
    with t_cmp:
        if df_all["Test"].nunique() < 2:
            st.info(tr("Comparison appears once two or more tests have finalised results."))
        else:
            cmp_df = df_all.groupby("Test", sort=False).agg(avg=("Percent", "mean"), first=("Date", "min"), students=("Roll", "count")).sort_values("first")
            st.markdown(tr("**Average score per test (%)**"))
            st.bar_chart(cmp_df["avg"].round(1), color="#ffd400")
            show_df(cmp_df.reset_index().rename(columns={"avg": "Avg %", "first": "Date", "students": "Students"}).round({"Avg %": 1}))
    with t_dist:
        bins = list(range(0, 101, 10))
        labels = [f"{b}-{b + 10}" for b in bins[:-1]]
        hist = pd.cut(df["Percent"], bins=bins, labels=labels, include_lowest=True, right=False)
        hist = hist.fillna(labels[-1]).value_counts().reindex(labels, fill_value=0)
        st.markdown(tr("**Score distribution (% bands)**"))
        st.bar_chart(hist, color="#ff2e97")
        c1, c2 = st.columns(2)
        with c1:
            st.markdown(tr("**Grade distribution**"))
            st.bar_chart(df["Grade"].value_counts().reindex(GRADES, fill_value=0), color="#00e5ff")
        with c2:
            st.markdown(tr("**Submissions per day**"))
            st.line_chart(pd.to_datetime(df["Date"]).value_counts().sort_index(), color="#ffd400")
        st.caption(trf("Median {0:.1f}% · Std. deviation {1:.1f} · Lowest {2:.1f}%", df['Percent'].median(), df['Percent'].std(ddof=0), df['Percent'].min()))
    with t_q:
        qdf = _question_frame(subs)
        avg = qdf.groupby("Q", sort=False)["pct"].mean().round(1)
        st.markdown(tr("**Average score per question (%)** — low bars flag difficult or poorly-taught topics"))
        st.bar_chart(avg, color="#7b2ff7")
        weak = avg[avg < 50]
        if len(weak):
            st.warning("Questions averaging below 50%: " + ", ".join(f"{q} ({v:.0f}%)" for q, v in weak.items()))
        by_type = qdf.groupby("Type")["pct"].mean().round(1)
        st.markdown(tr("**Average by question type (%)**"))
        st.bar_chart(by_type, color="#00ff9d")
    with t_students:
        c1, c2 = st.columns(2)
        c1.markdown(tr("**🏆 Top performers**"))
        show_df(df.nlargest(5, "Percent")[["Roll", "Student", "Percent", "Grade"]], c1)
        c2.markdown(tr("**🚨 Needs attention (below pass mark)**"))
        low = df[df["Percent"] < PASS_PERCENT].sort_values("Percent")[["Roll", "Student", "Percent", "Grade"]]
        show_df(low, c2) if len(low) else c2.success(tr("Everyone has passed 🎉"))
        st.markdown(tr("**All finalised results**"))
        show_df(df.sort_values("Percent", ascending=False))
        st.download_button(tr("📥 Download results (CSV)"), df.to_csv(index=False).encode("utf-8-sig"),
                           file_name=f"{store.slug}_results.csv", mime="text/csv")


def _all_departments_view():
    rows = []
    for dept in DEPARTMENTS:
        subs = DeptStore(dept).submissions()
        df = _results_frame(subs)
        rows.append({
            "Department": dept, "Submissions": len(subs), "Finalised": len(df),
            "Progress %": round(len(df) / len(subs) * 100) if subs else 0,
            "Avg %": round(df["Percent"].mean(), 1) if len(df) else None,
            "Pass rate %": round((df["Result"] == "PASS").mean() * 100) if len(df) else None,
        })
    summary = pd.DataFrame(rows)
    st.markdown(tr("**Departmental progress summary**"))
    show_df(summary)
    if summary["Avg %"].notna().any():
        st.markdown(tr("**Average score by department (%)**"))
        st.bar_chart(summary.set_index("Department")["Avg %"].dropna(), color="#ff2e97")
        st.markdown(tr("**Evaluation progress by department (%)**"))
        st.bar_chart(summary.set_index("Department")["Progress %"], color="#00e5ff")


def render_analytics(store, user):
    banner(tr("📊 Performance Analytics"), tr("Scores, distributions and progress — restricted to faculty"))
    if user["role"] == "admin":
        t1, t2 = st.tabs([f"🏛️ {dname(store.dept)}", tr("🌐 All Departments")])
        with t1:
            _department_view(store)
        with t2:
            _all_departments_view()
    else:
        _department_view(store)


# ======================================================================
# APP — Departmental Assessment & Grading Portal - entry point.   Run:  streamlit run app.py
# ======================================================================
st.session_state.setdefault("lang", DEFAULT_LANGUAGE)
apply_theme()
apply_admin_reset_secret()
ensure_admin_bootstrap()
try:
    maybe_auto_backup()          # once per session: backs up if the newest backup is old
except StorageError:
    pass

# ---------------------------------------------------------------- session & role
user = current_user()                    # enforces idle timeout
dept = st.session_state.get("dept")
if "flash" in st.session_state:
    st.warning(tr(st.session_state.pop("flash")))


def allowed_pages():
    pages = [P_HOME, P_FAQ, P_REVIEWS]
    if dept:
        pages += [P_TAKE, P_MATERIALS, P_LIBRARY, P_CARD]
    if user is None:
        pages.append(P_LOGIN)
    else:
        if can_manage(user, dept):
            pages += [P_CREATOR, P_TESTS, P_ROSTER, P_UPLOAD, P_LIBDESK, P_LIBSTOCK, P_EVAL, P_ANALYTICS]
        if is_admin(user):
            pages.append(P_ADMIN)
        pages.append(P_ACCOUNT)
    return pages


pages = allowed_pages()
if user and user.get("must_change"):
    pages = [P_ACCOUNT]                       # forced password change before anything else

# programmatic navigation requested by a previous run
if "_goto" in st.session_state:
    target = st.session_state.pop("_goto")
    if target in pages:
        st.session_state["nav"] = target
if st.session_state.get("nav") not in pages:
    st.session_state["nav"] = pages[0]

# ---------------------------------------------------------------- sidebar
with st.sidebar:
    logo = next((p for p in (BASE_DIR / n for n in LOGO_FILES) if p.exists()), None)
    if logo:
        st.image(str(logo), width=110)
    st.radio("🌐 Language / ভাষা", list(LANGS), key="lang", format_func=LANGS.get, horizontal=True)
    st.markdown(tr("## 🎓 Portal"))
    stu = current_student(dept) if dept else None
    if user is not None:
        st.markdown(trf("<span class='role-chip'>{0} · {1}</span>", user['role'].upper(), user['username']), unsafe_allow_html=True)
    elif not stu:
        st.markdown(tr("<span class='role-chip student'>STUDENT / GUEST</span>"), unsafe_allow_html=True)
    st.markdown(trf("**Department:** {0}", dept or tr("— not selected —")))
    if stu:
        st.markdown(trf("<span class='role-chip student'>🎓 {0} · {1}</span>", stu["name"], stu["roll"]), unsafe_allow_html=True)
        if st.button(tr("🚪 Student logout"), key="stu_logout"):
            student_logout()
            for k in [k for k in st.session_state if k.startswith("w_") or k.startswith("stu_")]:
                del st.session_state[k]
            st.rerun()
    page = st.radio(tr("Navigate"), pages, key="nav", label_visibility="collapsed", format_func=tr)
    sidebar_guide(user, dept)
    if user:
        st.caption(tr("Session auto-expires after 30 idle minutes."))
    st.caption(trf("© {0} {1}", COPYRIGHT_YEAR, INSTITUTION_NAME))

# ---------------------------------------------------------------- RBAC gate (defence in depth)
if page in TEACHER_PAGES and not can_manage(user, dept):
    audit("access_denied", user["username"] if user else "student", f"{page} / {dept}")
    st.error(tr("⛔ Access denied. This page is restricted to faculty of the selected department."))
    render_footer()
    st.stop()
if page in ADMIN_PAGES and not is_admin(user):
    audit("access_denied", user["username"] if user else "student", page)
    st.error(tr("⛔ Access denied. Administrators only."))
    render_footer()
    st.stop()

# ---------------------------------------------------------------- router
try:
    if page == P_HOME:
        render_home()
    elif page == P_LOGIN:
        render_login(dept)
    elif page == P_ACCOUNT and user:
        render_account(user)
    elif page == P_ADMIN:
        render_admin(user)
    elif page == P_FAQ:
        render_faq()
    elif page == P_REVIEWS:
        render_reviews(user)
    elif dept is None:
        st.warning(tr("Please select a department on the Home page first."))
    else:
        store = DeptStore(dept)
        if page == P_TAKE:
            render_assessment(store)
        elif page == P_MATERIALS:
            render_study_materials(store)
        elif page == P_LIBRARY:
            render_library(LibraryStore(dept))
        elif page == P_LIBDESK:
            render_library_desk(LibraryStore(dept), user)
        elif page == P_LIBSTOCK:
            render_library_stock(LibraryStore(dept), user)
        elif page == P_UPLOAD:
            render_materials_manager(store, user)
        elif page == P_TESTS:
            render_tests_manager(store, user)
        elif page == P_ROSTER:
            render_roster_manager(store, user)
        elif page == P_CARD:
            render_report_card(store)
        elif page == P_CREATOR:
            render_creator(store)
        elif page == P_EVAL:
            render_evaluation(store, user)
        elif page == P_ANALYTICS:
            render_analytics(store, user)
except StorageError as e:
    st.error(trf("💾 Storage problem: {0}", e))
    st.info(tr("Check the Supabase keys in Secrets and the setup SQL (Admin Console → Storage & Backup → Test connection)."))

render_footer()
