"""Optional final-copy checks after 'python3 -B build.py --keep'.

Requires pypdf, pdfplumber and Poppler's pdftotext and pdffonts.
These diagnostics concern the document and are separate from the proofs.
"""
import re
from pathlib import Path
from subprocess import check_output

import pdfplumber
from pypdf import PdfReader


ROOT = Path(__file__).resolve().parent
PDF = ROOT / "paper.pdf"
TEX = ROOT / "work" / "tex"
AUX_PATTERN = r"\\newlabel\{([^}]+)\}\{\{(\{[^{}]+\}|[^{}]+)\}\{([0-9]+)\}\{.*\}\{([^}]+)\}\{\}\}"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def normalized(value):
    return " ".join(value.split())


def source():
    main = (ROOT/"paper.tex").read_text()
    require("a4paper,hmargin=25mm,vmargin=27mm" in main, "Check requested margins")
    listed = re.findall(r"\\input\{(sections/[^}]+)\}", main)
    src = "\n".join((ROOT/(name + ".tex")).read_text() for name in listed)
    quoted = re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", src)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", src)
    require(len(bib) == len(set(bib)) and set(quoted) == set(bib), "citation list")
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    require(len(labels) == len(set(labels)), "nonunique labels")
    targets = re.findall(r"\\(?:ref|eqref|sect|app|Thm|Lem|Prop|Cor|Def|fig)\{([^}]+)\}", src)
    require(set(targets) <= set(labels), "missing targets")
    logs = (TEX/"paper.log").read_text(errors="replace")
    for bad in ("Warning:", "Overfull", "Underfull", "Missing character:", "Fatal error",
                "multiply defined", "undefined references", "undefined citations"):
        require(bad not in logs, "Check LaTeX log for "+bad)
    require(PDF.read_bytes() == (TEX/"paper.pdf").read_bytes(), "stale build")
    aux = (TEX/"paper.aux").read_text()
    # amsmath surrounds an explicit tag with an extra pair of braces.
    entries = [(key, number.strip("{}"), page, target)
               for key, number, page, target in re.findall(AUX_PATTERN, aux)]
    require(len(entries) == len(labels), "aux label count")
    require(set(labels) == {e[0] for e in entries}, "missing aux labels")
    for key, mm in (("h",25), ("v",27)):
        values = re.search(key+r"-part:\(.+?\)=\(([\d.]+)pt, ([\d.]+)pt, ([\d.]+)pt\)", logs)
        require(values is not None, "geometry report")
        require(all(abs(float(values[j])*25.4/72.27-mm) < .01 for j in (1,3)),
                "geometry margins")
    print("Source and aux agree.", len(listed), "inputs,", len(entries), "labels,",
          len(targets), "reference uses,", len(quoted), "citations,", len(bib), "items.")
    print("Final log free of warnings, box diagnostics and missing-character reports.")
    return entries, set(re.findall(r"\\href\{(https://[^}]+)\}", src))


def links(pdf, entries, urls):
    destinations = pdf.named_destinations
    lookup = {k: pdf.get_destination_page_number(v)+1 for k, v in destinations.items()}
    require(all(1 <= p <= len(pdf.pages) for p in lookup.values()), "destination outside PDF")
    for key, number, page, ident in entries:
        require(lookup.get(ident) == int(page), f"{key}, {number}, page {page}, target {ident}")
    internal = 0
    uri = set()
    for page in pdf.pages:
        for ref in page.get("/Annots", []):
            ann = ref.get_object()
            require(ann["/Subtype"] == "/Link", "non-link annotation")
            action = ann["/A"]
            kind = action["/S"]
            if kind == "/GoTo":
                require(action["/D"] in destinations, "dangling link")
                internal += 1
            elif kind == "/URI":
                uri.add(str(action["/URI"]))
            else:
                raise ValueError(f"unexpected action {kind}")
    require(uri == urls, f"URI disagreement {uri^urls}")
    print(len(lookup), "named destinations,", internal, "internal links,",
          len(uri), "unique external links. Every labeled destination on its aux page.")


def text_checks(pdf, entries):
    pp = check_output(["pdftotext", "-layout", str(PDF), "-"]).decode().split("\f")
    if not pp[-1].strip():
        pp.pop()
    require(len(pp) == len(pdf.pages), "text extraction length")
    for i, page in enumerate(pp, 1):
        require(page.strip().splitlines()[-1].strip() == str(i), "footer "+str(i))
        require("??" not in page and "\ufffd" not in page, "unresolved text on "+str(i))
    tags = [e for e in entries if e[3].startswith(("equation.", "AMS."))]
    for key, number, page, ident in tags:
        require("("+number+")" in pp[int(page)-1], "missing equation tag "+key)
    print(len(tags), "numbered equation tags found on their target pages.")
    contents = normalized(" ".join(pp[:2]))
    outline = [entry for entry in pdf.outline if not isinstance(entry, list)]
    require(len(outline) == 22, "main bookmarks")
    for mark in outline:
        n = pdf.get_destination_page_number(mark)+1
        key = normalized(mark.title)+" "+str(n)
        require(key in contents, "printed table of contents mismatch at "+key)
    whole = normalized(" ".join(pp))
    require("Shanghai Institute of Technology" in whole and "Haibo Lu" in whole, "author")
    require(whole.index("Declaration of AI use") <
            whole.index("GPT-6.3 Astra, accessed through Codex") < whole.index("References"), "AI disclosure")
    require(pdf.metadata.author == "Haibo Lu", "metadata")
    require(pdf.metadata.title in whole, "title")
    for bad in ("file://", "/home/", "/Users/", "/tmp/", "mailto:"):
        require(bad not in whole+str(pdf.metadata), "local data in PDF")
    lines = check_output(["pdffonts", str(PDF)]).decode().splitlines()[2:]
    require(all(line.split()[-5] == "yes" for line in lines), "font embedding")
    print(len(pp), "consecutive printed page numbers,", len(outline), "printed contents entries",
          "matched to bookmarks,", len(lines), "embedded fonts.")
    print("Author, title and AI declaration before references verified.")


def attachment(pdf):
    from hashlib import sha256
    from io import BytesIO
    from zipfile import ZipFile
    import make_data
    name = "proof-data.zip"
    require(list(pdf.attachments) == [name], "attachment names")
    blobs = pdf.attachments[name]
    require(len(blobs) == 1, "duplicate attachment")
    data = blobs[0]
    require(data == (ROOT/name).read_bytes() == make_data.render(), "stale embedded source")
    digest = sha256(data).hexdigest()
    text = check_output(["pdftotext", "-layout", str(PDF), "-"]).decode()
    require(text.count(digest) == 1, "missing or split attachment digest")
    with ZipFile(BytesIO(data)) as zf:
        entries = make_data.inputs()
        require(zf.namelist() == list(entries), "unexpected ZIP members")
        for member, raw in entries.items():
            require(zf.read(member) == raw, "embedded mismatch: " + member)
    print(len(entries), "attachment members match. Printed SHA256", digest)


def geometry():
    unit = 72/25.4
    extents = []
    separations = []
    close_pages = []
    with pdfplumber.open(PDF) as doc:
        for i, pg in enumerate(doc.pages, 1):
            w, h = pg.width, pg.height
            require(abs(w-210*unit) < 0.01 and abs(h-297*unit) < 0.01, "page size")
            require(pg.rotation == 0, "rotated page")
            body = [c for c in pg.chars if c["top"] < h-23*unit and c["text"].strip()]
            foot = [c for c in pg.chars if c["top"] >= h-23*unit and c["text"].strip()]
            require("".join(c["text"] for c in foot) == str(i), "page number area")
            extents.append((min(c["x0"] for c in body), w-max(c["x1"] for c in body),
                            min(c["top"] for c in body), h-max(c["bottom"] for c in body)))
            gap = min(c["top"] for c in foot)-max(c["bottom"] for c in body)
            separations.append(gap)
            if extents[-1][3] < 27*unit-6:
                close_pages.append(i)
            pg.close()
    bounds = list(map(min, zip(*extents)))
    # Geometry's text block was checked in the log. Individual glyph boxes may
    # protrude, e.g. an operator limit in the last displayed formula on a page.
    require(min(bounds) > 0 and min(separations) > 0, "text outside page or footer collision")
    print("A4 portrait throughout. TeX geometry reports 25 mm horizontal and 27 mm vertical.")
    print("Smallest distances to body character boxes, in PDF points (L R T B)",
          *(f"{v:.2f}" for v in bounds))
    print("Smallest vertical gap between body and footer character boxes in PDF points",
          f"{min(separations):.2f}")
    print("Pages for visual inspection with a glyph box more than 6 pt below the text block",
          close_pages)


if __name__ == "__main__":
    ent, addresses = source()
    doc = PdfReader(PDF)
    links(doc, ent, addresses)
    text_checks(doc, ent)
    attachment(doc)
    geometry()
    print("PASS document checks")

