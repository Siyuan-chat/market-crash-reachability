"""Offline integrity check for the English Gate 4 review package.

No network, Word or TeX installation is required. This checks file identity
and document structure. It does not test mathematical claims.
"""
import csv
from hashlib import sha256
from pathlib import Path
import re
from xml.etree import ElementTree as ET
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
REVIEW = ROOT / "submission/v20-gate4-siam-review"
FROZEN = ROOT / "submission/v20-gate3-activity-recovery"
STEM = "V20_EN_SIAM_Review"
MANIFEST_SHA256 = "62e84e259d8424828cc8f8a38d62495a70b0aa7ee4b56e2d20928be3673e558e"


def require(ok, description):
    if not ok:
        raise ValueError(description)


def check():
    manifest = (REVIEW / "SHA256SUMS").read_bytes()
    require(sha256(manifest).hexdigest() == MANIFEST_SHA256, "Wrong Gate 4 manifest")
    files = {}
    for record in manifest.decode("ascii").splitlines():
        digest, path = record.split("  ", 1)
        content = (REVIEW / path).read_bytes()
        require(sha256(content).hexdigest() == digest, f"Digest mismatch for {path}")
        files[path] = content

    figures = {f"figures/{p.name}": p.read_bytes()
               for p in (FROZEN / "figures").glob("Fig*.pdf")}
    require(len(figures) == 6, "Expected six original figures")
    for name, data in figures.items():
        require(files[name] == data, f"Figure mismatch for {name}")
    bib = ROOT / "submission/v16-three-certified-constructions/references.bib"
    require(files["references.bib"] == bib.read_bytes(), "Unexpected bibliography")
    require(files[STEM + ".pdf"].startswith(b"%PDF-"), "Invalid PDF header")

    with ZipFile(REVIEW / (STEM + "_Source.zip")) as archive:
        require(archive.testzip() is None, "Broken source archive")
        for name in ["references.bib", *figures]:
            require(archive.read(name) == files[name], f"Archive mismatch for {name}")
        # The reviewed Windows ZIP uses CRLF. Git stores TeX as LF.
        require(archive.read("main.tex").replace(b"\r\n", b"\n") == files["main.tex"],
                "Typeset source differs from repository TeX")
        macros = "third_party/siam/siamonline_250211_complete.zip"
        require(archive.read(macros) == (ROOT / macros).read_bytes(),
                "Incomplete SIAM distribution")
        with ZipFile(ROOT / macros) as original:
            for name in ["siamonline250211.cls", "siamplain.bst"]:
                require(archive.read(name) == original.read(name), f"Changed {name}")

    text = files["main.tex"].decode("utf-8")
    crosswalk = (ROOT / "research/v20-gate3/gate4/audit_2026-11-12"
                 / "GATE4_131_LABEL_WORD_CROSSWALK.csv")
    with crosswalk.open(encoding="utf-8-sig", newline="") as stream:
        rows = list(csv.DictReader(stream))
    expected = {row["label"] for row in rows}
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    require(len(labels) == len(set(labels)), "Duplicate TeX label")
    require(len(expected) == 131 and expected <= set(labels), "Missing Gate 3 labels")
    require(text.count(r"\begin{proof}") == text.count(r"\end{proof}") == 33,
            "Unexpected proof count")
    numbers = [row["SIAM_number"] for row in rows if row["label_type"] == "eq"]
    with ZipFile(REVIEW / (STEM + ".docx")) as word:
        require(word.testzip() is None, "Broken Word archive")
        doc = ET.fromstring(word.read("word/document.xml"))
    ns = {"w": "http://schemas.openxmlformats.org/wordprocessingml/2006/main",
          "m": "http://schemas.openxmlformats.org/officeDocument/2006/math"}
    for tag, total in [("w:drawing", 6), ("w:tbl", 2), ("m:oMath", 1331)]:
        require(len(doc.findall(".//" + tag, ns)) == total, f"Unexpected count of {tag}")
    actual = []
    for paragraph in doc.findall("w:body/w:p", ns):
        style = paragraph.find("w:pPr/w:pStyle", ns)
        if style is None or style.get("{" + ns["w"] + "}val") != "Eq":
            continue
        plain = "".join(t.text or "" for t in paragraph.findall(".//w:t", ns))
        actual.extend(re.findall(r"\(([A-E0-9]+\.\d+)\)", plain))
    require(len(numbers) == 65 and actual == numbers, "Word equation numbering differs")
    print(f"PASS V20 review: {len(files)} files, 131 labels, 65 equation numbers, 33 proofs")


if __name__ == "__main__":
    check()
