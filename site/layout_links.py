"""Build HTML page anchors and click rectangles from the two compiled PDFs.

Run after compiling paper and guide, with PyMuPDF 1.28.2. All coordinates are
PDF points from the top left of the visible page. Page numbers start at one.
No PDFs or TeX build products are modified.
"""

import json
import re
from pathlib import Path

import pymupdf


SITE = Path(__file__).resolve().parent
PAPER = SITE.parent / "paper"
OUTPUT = SITE / "layout-links.json"
LABEL = re.compile(r"\\newlabel\{([^}]+)\}\{\{[^}]*\}\{\d+\}\{.*\}\{([^}]+)\}\{[^}]*\}\}\s*")
SECTION = re.compile(r"(?:section|subsection|subsubsection|appendix)\.(supp\.)?([A-H\d.]+)")


def tex_labels(name):
    labels = {}
    for line in (PAPER / "build" / f"{name}.aux").read_text(encoding="utf8").splitlines():
        if not line.startswith(r"\newlabel"):
            continue
        match = LABEL.fullmatch(line)
        if not match or match[1] in labels:
            raise ValueError(f"Invalid or duplicate label in {name}.aux: {line}")
        labels[match[1]] = match[2]
    return labels


def destination(doc, entry):
    # resolve_names() returns PDF user space, unlike get_links()['from'].
    # The destination page is authoritative, even when TeX wrote the label
    # just before a page break (e.g. Theorem F.5).
    page = doc[entry["page"]]
    point = pymupdf.Point(entry["to"]) * page.transformation_matrix
    if not page.rect.contains(point):
        raise ValueError(f"Off-page destination: {entry}")
    return [page.number + 1, round(point.y, 3)]


def heading(doc, title):
    hits = [(page.number + 1, round(block[1], 3)) for page in doc
            for block in page.get_text("blocks") if block[4].strip() == title]
    if len(hits) != 1:
        raise ValueError(f"Expected a single heading for {title}, found {hits}")
    return list(hits[0])


def back_link(page, y, number):
    # A PDF word can combine the superscript with the first word in the note.
    # Use the isolated superscript span for a return link, leaving prose alone.
    spans = [s for b in page.get_text("dict")["blocks"] for line in b.get("lines", ())
             for s in line["spans"] if s["text"] == number and abs(s["bbox"][1] - y) < 3
             and s["size"] < 7 and s["bbox"][0] < 100]
    if len(spans) != 1:
        raise ValueError(f"Cannot locate footnote marker {number} on page {page.number + 1}")
    rect = pymupdf.Rect(spans[0]["bbox"]) + (-2, -1, 0.4, 1)
    return [page.number + 1, *(round(v, 3) for v in rect), "#note-ref-" + number]


def extract(doc, name):
    labels = tex_labels(name)
    named = doc.resolve_names()
    targets = {}
    anchors = {}
    for key, dest in labels.items():
        anchors[key] = destination(doc, named[dest])
        targets.setdefault(dest, key)  # Four destinations have two TeX names.
    if name == "paper":
        anchors["abstract"] = heading(doc, "Abstract")
        anchors["references"] = heading(doc, "References")
        for dest, entry in named.items():
            section = SECTION.fullmatch(dest)
            if section:
                key = "section-" + ("S" if section[1] else "") + section[2]
            elif dest.startswith("cite."):
                key = "bib-" + dest[5:]
            elif dest.startswith("Hfootnote."):
                key = "note-" + dest.split(".")[1]
            elif dest.startswith("remark.") and dest not in targets:
                key = "statement-" + dest[7:]
            else:
                continue
            anchors[key] = destination(doc, entry)
            targets.setdefault(dest, key)

    links, returns = [], []
    external = 0
    for page in doc:
        for link in page.get_links():
            box = link["from"]
            if box.is_empty or not page.rect.contains(box):
                raise ValueError(f"Invalid link on {name} page {page.number + 1}: {link}")
            if link.get("uri", "").startswith("https://"):
                href = link["uri"]
                external += 1
            else:
                dest = link["nameddest"]
                key = targets[dest]
                href = "#" + key
                if destination(doc, link) != anchors[key]:
                    raise ValueError(f"PDF link and destination differ for {key}")
                if dest.startswith("Hfootnote."):
                    number = key[5:]
                    anchors["note-ref-" + number] = [page.number + 1, round(box.y0, 3)]
                    p, y = anchors[key]
                    returns.append(back_link(doc[p - 1], y, number))
            links.append([page.number + 1, *(round(v, 3) for v in box), href])

    counts = len(labels), len(links) - external, external, len(returns)
    expected = (272, 409, 55, 9) if name == "paper" else (25, 15, 0, 0)
    if counts != expected:
        raise ValueError(f"{name} label, internal, external, return counts {counts} != {expected}")
    links.extend(returns)
    missing = {link[-1][1:] for link in links if link[-1].startswith("#")} - anchors.keys()
    if missing:
        raise ValueError(f"{name}: unresolved HTML destinations {missing}")
    print(f"{name}: {len(anchors)} anchors, {len(links)} links including {len(returns)} note returns")
    return {"anchors": anchors, "links": links}


if __name__ == "__main__":
    result = {}
    for name in ("paper", "guide"):
        with pymupdf.open(PAPER / f"{name}.pdf") as doc:
            result[name] = extract(doc, name)
    OUTPUT.write_text(json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n",
                      encoding="utf8", newline="\n")
