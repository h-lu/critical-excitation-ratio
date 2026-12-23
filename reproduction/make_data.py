"""Assemble the PDF attachment without including the PDF or generated digest.

Each member is stored verbatim. The PDF may compress the entire attachment.
Do not glob private files, work trees, logs from new runs, or derived archives.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_STORED

ROOT = Path(__file__).resolve().parent
EXPLICIT = ("INPUTS.md", "README.md", "paper.tex", "audit_tables.py", "audit_data.py",
            "audit_focus.py", "audit_pdf.py", "build.py", "make_data.py", "reproduce.py",
            "certificates/tree.txt", "figures/plot.py", "figures/curves.tex",
            "references/PRIMARY.md")
PATTERNS = ("sections/*.tex", "checks/*.py", "checks/three/*.py", "checks/four/*.py",
            "checks/four/*.json", "results/*.txt", "results/four/*.txt")


def inputs():
    names = set(EXPLICIT)
    for pattern in PATTERNS:
        names.update(p.relative_to(ROOT).as_posix() for p in ROOT.glob(pattern))
    entries = {name: (ROOT/name).read_bytes() for name in sorted(names)}
    entries["DATA.sha256"] = "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in entries.items()
    ).encode("ascii")
    return entries


def render():
    buffer = BytesIO()
    with ZipFile(buffer, "w", compression=ZIP_STORED) as zf:
        for name, data in inputs().items():
            info = ZipInfo(name, date_time=(2026, 12, 23, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            zf.writestr(info, data)
    return buffer.getvalue()


def prepare():
    payload = render()
    digest = sha256(payload).hexdigest()
    (ROOT/"proof-data.zip").write_bytes(payload)
    (ROOT/"proof-id.tex").write_text("\\def\\proofdigest{"+digest+"}\n", encoding="ascii")
    print("Embedded source archive SHA256", digest)


if __name__ == "__main__":
    prepare()
