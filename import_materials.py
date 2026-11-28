#!/usr/bin/env python3
"""
Bulk-import old study materials (syllabus, notes, question papers ...) into the portal's Supabase storage.

1. Download your files from Google Drive and arrange them like this:

       drive_export/
         Physics/
           Syllabus/            Sem1_Syllabus.pdf
           Lecture Notes/       Mechanics/Unit1_notes.pdf        (an extra sub-folder becomes the "Subject")
           Previous Year Questions/   2024_paper.pdf
         Chemistry/
           Syllabus/ ...

   - First-level folder  = department name (exactly as in the portal, e.g. "Computer Science")
   - Second-level folder = category (Syllabus, Lecture Notes, Previous Year Questions, Assignments, Reference Books)
   - "Sem1", "Semester 2" ... in a folder or file name sets the semester automatically.

2. Run (Windows):   py import_materials.py drive_export --dry-run        <- shows what WOULD happen
                    py import_materials.py drive_export                  <- really uploads
   Keys: set SUPABASE_URL and SUPABASE_SERVICE_KEY in the environment (or use --url / --key).

Safe to run again: files already imported (same name and size in the same department/folder) are skipped.
Do not run it while teachers are uploading materials at the same moment.
"""
import argparse
import json
import mimetypes
import os
import re
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import quote

import requests

# ---- keep in sync with question.py -------------------------------------------------------------
DEPARTMENTS = ["Bengali", "English", "Philosophy", "Political Science", "History", "Geography", "Sanskrit",
               "Economics", "Sociology", "Education", "Physics", "Chemistry", "Mathematics", "Electronics",
               "Computer Science", "Botany", "Zoology", "Food & Nutrition", "Commerce", "Library Science",
               "CVAC", "IDC", "AECC"]
CATEGORIES = {"syllabus": "Syllabus", "notes": "Lecture Notes", "pyq": "Previous Year Questions",
              "assignment": "Assignments / Question Banks", "reference": "Reference Books & Other"}
ALLOWED = {"pdf", "doc", "docx", "ppt", "pptx", "xls", "xlsx", "txt", "png", "jpg", "jpeg", "zip"}
MAX_MB = 25
BUCKET = "portal-files"
IST = timezone(timedelta(hours=5, minutes=30))
SKIP_NAMES = {".ds_store", "thumbs.db", "desktop.ini"}


def slugify(name):
    return re.sub(r"[^a-z0-9]+", "-", str(name).lower()).strip("-")


def guess_category(folder, default):
    f = folder.lower()
    for words, code in (
        (("syllab", "curricul"), "syllabus"),
        (("pyq", "previous", "question paper", "old paper", "exam paper", "qp", "papers"), "pyq"),
        (("assign", "question bank", "worksheet", "practice"), "assignment"),
        (("note", "lecture", "slide", "ppt", "study material", "material"), "notes"),
        (("book", "reference", "ebook", "other", "misc"), "reference"),
    ):
        if any(w in f for w in words):
            return code
    return default


def guess_semester(*parts):
    for p in parts:
        m = re.search(r"sem(?:ester)?[\s_\-]*([1-8])(?!\d)", p, re.I)
        if m:
            return m.group(1)
    return "General"


# ---- storage targets ---------------------------------------------------------------------------
class Supabase:
    def __init__(self, url, key):
        self.url = url.rstrip("/")
        self.s = requests.Session()
        self.s.headers["apikey"] = key
        if not key.startswith("sb_"):
            self.s.headers["Authorization"] = f"Bearer {key}"

    def _req(self, method, path, ok=(), **kw):
        r = self.s.request(method, self.url + path, timeout=60, **kw)
        if r.status_code >= 400 and r.status_code not in ok:
            sys.exit(f"Supabase error {r.status_code}: {r.text[:300]}")
        return r

    def docs(self, prefix):
        out, offset = [], 0
        while True:
            rows = self._req("GET", "/rest/v1/documents", params={"path": f"like.{prefix}*", "select": "path,data",
                             "order": "path.asc", "limit": "1000", "offset": str(offset)}).json()
            out += [(r["path"], r["data"]) for r in rows]
            if len(rows) < 1000:
                return out
            offset += 1000

    def put(self, key, data):
        self._req("POST", "/rest/v1/documents", params={"on_conflict": "path"},
                  headers={"Prefer": "resolution=merge-duplicates,return=minimal", "Content-Type": "application/json"},
                  data=json.dumps({"path": key, "data": data}).encode("utf-8"))

    def put_file(self, key, data, ctype):
        self._req("POST", f"/storage/v1/object/{BUCKET}/{quote(key, safe='/')}", data=data,
                  headers={"x-upsert": "true", "Content-Type": ctype})

    def prepare(self):
        self._req("GET", "/rest/v1/documents", params={"select": "path", "limit": "1"})   # table must exist
        if self._req("GET", f"/storage/v1/bucket/{BUCKET}", ok=(400, 404)).status_code != 200:
            self._req("POST", "/storage/v1/bucket", ok=(409,), json={"id": BUCKET, "name": BUCKET, "public": False})


class Local:
    """Writes into the portal's local ./data folder layout (for testing)."""
    def __init__(self, root):
        self.root = Path(root)

    def docs(self, prefix):
        d = self.root / prefix.rstrip("/")
        return [(f"{prefix.rstrip('/')}/{f.stem}", json.loads(f.read_text(encoding="utf-8"))) for f in sorted(d.glob("*.json"))] if d.is_dir() else []

    def put(self, key, data):
        p = self.root / f"{key}.json"
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")

    def put_file(self, key, data, ctype):
        p = self.root / "files" / key
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)

    def prepare(self):
        pass


# ---- main --------------------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description="Import old study materials into the portal.")
    ap.add_argument("folder", help="the exported folder (Department/Category/file...)")
    ap.add_argument("--dry-run", action="store_true", help="only show what would be imported")
    ap.add_argument("--url", default=os.environ.get("SUPABASE_URL"))
    ap.add_argument("--key", default=os.environ.get("SUPABASE_SERVICE_KEY"))
    ap.add_argument("--local", help="write into a local data folder instead of Supabase (testing)")
    ap.add_argument("--uploader", default="Imported from Google Drive")
    ap.add_argument("--default-category", default="reference", choices=list(CATEGORIES),
                    help="category for files placed directly inside a department folder")
    a = ap.parse_args()

    root = Path(a.folder)
    if not root.is_dir():
        sys.exit(f"Folder not found: {root}")
    if a.local:
        target = Local(a.local)
    elif a.url and a.key:
        target = Supabase(a.url, a.key)
    elif a.dry_run:
        target = None
    else:
        sys.exit("Set SUPABASE_URL and SUPABASE_SERVICE_KEY (or use --url / --key).")
    if target and not a.dry_run:
        target.prepare()

    by_name = {d.lower(): d for d in DEPARTMENTS}
    plan, skipped = [], []
    for dept_dir in sorted(p for p in root.iterdir() if p.is_dir()):
        dept = by_name.get(dept_dir.name.strip().lower())
        if not dept:
            skipped.append((str(dept_dir.name), "not a department name in the portal (spelling must match exactly)"))
            continue
        for f in sorted(p for p in dept_dir.rglob("*") if p.is_file()):
            rel = f.relative_to(dept_dir).parts
            ext = f.suffix.lower().lstrip(".")
            if f.name.lower() in SKIP_NAMES or f.name.startswith(("~$", ".")):
                continue
            if ext not in ALLOWED:
                skipped.append((f"{dept}/{'/'.join(rel)}", f"file type .{ext} not allowed")); continue
            if f.stat().st_size > MAX_MB * 1024 * 1024:
                skipped.append((f"{dept}/{'/'.join(rel)}", f"larger than {MAX_MB} MB")); continue
            cat = guess_category(rel[0], a.default_category) if len(rel) > 1 else a.default_category
            subject = " / ".join(rel[1:-1])
            plan.append({"dept": dept, "path": f, "cat": cat, "subject": subject, "semester": guess_semester(*rel),
                         "title": re.sub(r"\s+", " ", f.stem.replace("_", " ")).strip()})

    print(f"\nFound {len(plan)} file(s) to import, {len(skipped)} skipped.\n")
    done = dup = 0
    existing, seq = {}, {}
    for it in plan:
        dept, slug = it["dept"], slugify(it["dept"])
        prefix = f"departments/{slug}/materials/"
        if dept not in existing and target:
            docs = target.docs(prefix)
            existing[dept] = {(d["category"], d["filename"], d["size"]) for _, d in docs}
            seq[dept] = max([int(k.rsplit("-", 1)[-1]) for k, _ in docs], default=0)
        size = it["path"].stat().st_size
        tag = f"{dept:<18} {CATEGORIES[it['cat']]:<30} sem:{it['semester']:<8} {it['title'][:50]}"
        if target and (it["cat"], it["path"].name, size) in existing[dept]:
            print("  = already imported  ", tag); dup += 1; continue
        if a.dry_run or not target:
            print("  + would import      ", tag); continue
        seq[dept] += 1
        mid = f"MAT-{seq[dept]:04d}"
        safe = re.sub(r"[^A-Za-z0-9._-]", "_", it["path"].name)[-90:]
        rel = f"materials/{it['cat']}/{mid}_{safe}"
        target.put_file(f"departments/{slug}/{rel}", it["path"].read_bytes(), mimetypes.guess_type(safe)[0] or "application/octet-stream")
        target.put(prefix + mid, {"title": it["title"], "category": it["cat"], "subject": it["subject"], "semester": it["semester"],
                                  "description": "", "uploaded_by": a.uploader, "id": mid, "filename": it["path"].name,
                                  "path": rel, "size": size, "uploaded_at": datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S")})
        existing[dept].add((it["cat"], it["path"].name, size)); done += 1
        print("  ✓ imported          ", tag)
    for name, why in skipped:
        print("  ! skipped           ", name, "->", why)
    print(f"\nDone. imported: {done} · already there: {dup} · skipped: {len(skipped)}" + ("  (dry run - nothing was written)" if a.dry_run else ""))


if __name__ == "__main__":
    main()
