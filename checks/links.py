"""Check relative document links and line ranges from the repository root."""
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def main():
    files = list(ROOT.glob("*.md"))
    for folder in ("docs", "formal", "paper", "site", "video", "video/series", "video/overview180"):
        files.extend((ROOT / folder).glob("*.md"))
    files.extend((ROOT / "video/series").glob("[0-9][0-9]/transcript.md"))
    count = 0
    for path in files:
        text = path.read_text(encoding="utf-8")
        for url in re.findall(r"\]\(([^)\s]+)\)", text):
            link = urlsplit(url)
            if link.scheme:
                continue
            target = (path.parent / unquote(link.path)).resolve() if link.path else path
            if not target.is_relative_to(ROOT) or not target.exists():
                raise ValueError(f"{path.name} links to {url}")
            fragment = link.fragment
            if target.suffix == '.pdf' and fragment.startswith('page='):
                maximum = {'paper.pdf': 70, 'guide.pdf': 10}[target.name]
                if not 1 <= int(fragment[5:]) <= maximum:
                    raise ValueError(f'{path.name} points outside {url}')
            elif re.fullmatch(r"L\d+(?:-L\d+)?", fragment):
                lines = target.read_text(encoding="utf-8").splitlines()
                if not all(1 <= int(x) <= len(lines) for x in re.findall(r"\d+", fragment)):
                    raise ValueError(f"{path.name} points outside {url}")
            elif fragment and target.suffix == ".md":
                heads = re.findall(r"^#+ (.*)$", target.read_text(encoding="utf-8"), re.M)
                anchors = {re.sub(r"[^\w -]", "", s.lower()).replace(" ", "-") for s in heads}
                if fragment not in anchors:
                    raise ValueError(f"Missing section in {url}")
            count += 1
    print(f"PASS {count} local links across {len(files)} documents")


if __name__ == "__main__":
    main()
