"""Export the two R03 pgfplots and six supplement figures without rasterising.

Run with Python and PyMuPDF 1.28.2. The optional argument is the paper folder.
The original PDFs are never saved. The main plots are anchored to the printed
captions so a change in pagination alone does not break the crop. Recheck the
crop boxes if the layout changes. Embed the standalone SVGs via HTML img.
"""

import argparse
import re
from contextlib import ExitStack
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape

import pymupdf as pdf


BASE = Path(__file__).resolve().parent
MAIN = (
    # left, top relative to caption, right, bottom relative to caption, labels
    (93, -199, 502, -8, ("Dollar ledger", "Forward order", "Reverse order")),
    (75, -195, 524, -7, ("Scalar floor boundary", "Turnover lower bound", "Impact only")),
)
DESCRIPTIONS = (
    ("Two orders of the same six transfers",
     "The two ledger paths differ only at step 3, where the forward path reaches +1 and the reverse path reaches −1."),
    ("Price floors and required sales",
     "The floor threshold falls from 4 toward 1 as p approaches 1 from below. At p = 0, required sales rise sharply near log 2 for K = 4."),
    ("Paired dollar transfer from seller i to buyer j",
     "Seller and buyer record opposite dollar flows. Each records the full transfer as gross activity, so the total activity is twice the transfer."),
    ("Sensitivity of log prices",
     "The three curves meet at x = 1. As price falls, sensitivity rises most for p = 0, rises less for p = 1, and stays at 1 for p = 2."),
    ("Ten-asset halving trajectory",
     "The ten assets take turns at the high price. All finish at half their initial price at time 40."),
    ("Nine targets and one compensator",
     "On a logarithmic price scale, nine targets finish at 0.0001 and the compensator returns to 1 at time 4."),
    ("Prices over two sessions",
     "Five targets reach 3/4 at time 20 and finish at 9/16. The five compensators finish above their initial price."),
    ("Maximum gross share rate over two sessions",
     "The maximum rate stays below 0.133 in the first session, drops at time 20 and remains below 0.04 in the second session."),
)


def main_plot(document, number):
    left, top, right, bottom, anchors = MAIN[number - 1]
    hits = [(page, round(rect.y0)) for page in document
            for rect in page.search_for(f"Figure {number}:") if rect.x0 < 85]
    if len(hits) != 1:
        raise ValueError(f"Figure {number}: expected a single caption, got {len(hits)}")
    page, baseline = hits[0]
    box = pdf.Rect(left, baseline + top, right, baseline + bottom)
    if not page.rect.contains(box):
        raise ValueError(f"Figure {number}: crop outside page")
    page.clip_to_rect(box)  # Remove unrelated hidden page content, in memory only.
    page.set_cropbox(box)
    text = page.get_text()
    if not all(label in text for label in anchors) or "Figure" in text:
        raise ValueError(f"Figure {number}: check plot labels and caption exclusion")
    return page


def export(page, number):
    title, desc = DESCRIPTIONS[number - 1]
    source = page.get_svg_image(text_as_path=True)
    opening, body = source.split(">", 1)
    svg = (
        opening + ' role="img" aria-labelledby="title desc">\n'
        f'<title id="title">{escape(title)}</title>\n'
        f'<desc id="desc">{escape(desc)}</desc>\n'
        '<rect width="100%" height="100%" fill="#fff"/>'
        + body
    )
    doc = ET.fromstring(svg)
    allowed = {"svg", "defs", "path", "clipPath", "use", "g", "title", "desc", "rect"}
    ids = {node.attrib["id"] for node in doc.iter() if "id" in node.attrib}
    for node in doc.iter():
        if node.tag.split("}")[-1] not in allowed:
            raise ValueError(f"Unexpected SVG element: {node.tag}")
        for key, value in node.attrib.items():
            if key.endswith("href") and (not value.startswith("#") or value[1:] not in ids):
                raise ValueError(f"Invalid glyph reference: {value}")
            if key == "clip-path" and value[5:-1] not in ids:
                raise ValueError(f"Invalid clip: {value}")
    if "data-text=" not in svg or (number != 3 and "stroke-dasharray=" not in svg):
        raise ValueError(f"Figure {number}: missing glyphs or dashed lines")
    return svg


def run(paper):
    tex = (paper / "supplement.tex").read_text(encoding="utf-8")
    inputs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{(figures/Fig\d+_[\w-]+\.pdf)\}", tex)
    if len(inputs) != 6 or any(not path.startswith(f"figures/Fig{i:02d}_")
                               for i, path in enumerate(inputs, 1)):
        raise ValueError("Review the changed sequence of supplementary figures")
    with ExitStack() as stack:
        man = stack.enter_context(pdf.open(paper / "paper.pdf"))
        pages = [main_plot(man, i) for i in (1, 2)]
        pages.extend(stack.enter_context(pdf.open(paper / filename))[0] for filename in inputs)
        rendered = [export(page, n) for n, page in enumerate(pages, 1)]
        figures = BASE / "figures"
        figures.mkdir(exist_ok=True)
        for n, svg in enumerate(rendered, 1):
            dest = figures / f"fig{n}.svg"
            dest.write_text(svg, encoding="utf-8", newline="\n")
            print(dest.name, ET.fromstring(svg).attrib["viewBox"], dest.stat().st_size)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=Path, nargs="?", default=BASE.parent / "paper")
    run(parser.parse_args().paper.resolve())
