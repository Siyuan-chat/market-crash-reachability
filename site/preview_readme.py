"""Render an offline README preview. Run python -B site/preview_readme.py after the site build.

Use the site's Markdown and MathML dependencies. Add --check-pages to reject
missing destination anchors when the current Pages tree is available.
"""
import argparse
import base64
import json
import re
import xml.etree.ElementTree as ET
from html import escape
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

from latex2mathml.converter import convert
from markdown_it import MarkdownIt
from mdit_py_plugins.dollarmath import dollarmath_plugin

from reading import SITE


ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "build" / "acceptance" / "README.html"
PAGES = ROOT / "build" / "pages"
WORKFLOWS = "https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/"
EXPECTED = {"paper.yml", "lean.yml", "pages.yml"}
FILM = "When-Can-Markets-Crash-Without-News.mp4"
HOME = "../pages/index.html"


def local_link(href: str) -> str:
    """Keep the site's queries and fragments, including deep links from a file URL."""
    parts = urlsplit(href)
    if href.startswith(SITE):
        page = href[len(SITE):]
        if not urlsplit(page).path:
            page = "index.html" + page
        return "../pages/" + page
    if parts.scheme == "https" or href.startswith("#"):
        return href
    if parts.scheme or parts.netloc or not parts.path or parts.path.startswith("/"):
        raise ValueError(f"Unexpected README URL {href}")
    return "../../" + href.removesuffix("?raw=1")


def player() -> str:
    # A self-contained track also works when browsers restrict file-to-file requests.
    srt = (ROOT / "video" / "English.srt").read_text(encoding="utf-8")
    vtt = "WEBVTT\n\n" + re.sub(r"(\d\d:\d\d:\d\d),(\d{3})", r"\1.\2", srt)
    track = base64.b64encode(vtt.encode()).decode("ascii")
    return (
        '<video controls playsinline preload="none" width="1920" height="1080" '
        'aria-label="Earlier companion film with English captions" poster="../../video/Cover.png" '
        f'src="../../video/{FILM}">'
        f'<track kind="captions" srclang="en" label="English" src="data:text/vtt;base64,{track}">'
        f'<a href="../../video/{FILM}">Open the overview film</a></video>'
    )


def formula(tex: str, options: dict) -> str:
    math = convert(tex, display="block" if options["display_mode"] else "inline")
    ET.fromstring(math)
    return math


def article(source: str) -> str:
    md = (MarkdownIt("commonmark", {"html": True})
          .enable("table").use(dollarmath_plugin, renderer=formula))
    tokens = md.parse(source)
    badges = set()
    headings = set()
    players = 0
    for i, token in enumerate(tokens):
        if token.type == "heading_open":
            slug = re.sub(r"[^\w -]", "", tokens[i + 1].content.lower()).replace(" ", "-")
            if slug in headings:
                raise ValueError(f"Duplicate heading {slug}")
            headings.add(slug)
            token.attrSet("id", slug)
        if token.type == "html_block" and not re.fullmatch(
            r"<details>\s*<summary>[^<>]+</summary>|</details>", token.content.strip()
        ):
            raise ValueError("Unsupported raw HTML in the README")
        children = token.children or []
        for j, child in enumerate(children):
            if child.type == "html_inline":
                raise ValueError("Unexpected inline HTML in the README")
            if child.type == "text" and re.fullmatch(
                r"https://github.com/user-attachments/assets/[0-9a-f-]{36}", child.content
            ):
                players += 1
                child.type, child.content = "html_inline", player()
            elif child.type == "link_open":
                href = child.attrGet("href")
                child.attrSet("href", local_link(href))
                if href.endswith("?raw=1"):
                    child.attrSet("download", "")
            elif child.type == "image":
                src = child.attrGet("src")
                if not src.startswith(WORKFLOWS):
                    if urlsplit(src).scheme:
                        raise ValueError(f"External image in offline preview {src}")
                    child.attrSet("src", local_link(src))
                    continue
                # Offline links have no color or wording suggesting a live CI result.
                name = src.removeprefix(WORKFLOWS).removesuffix("/badge.svg")
                if (name not in EXPECTED or name in badges
                        or not (ROOT / ".github" / "workflows" / name).is_file()
                        or src != WORKFLOWS + name + "/badge.svg"
                        or j == 0 or children[j - 1].attrGet("href") != WORKFLOWS + name):
                    raise ValueError(f"Unexpected workflow badge {src}")
                badges.add(name)
                child.type = "html_inline"
                child.content = f'<span class="workflow">{escape(child.content)} ↗</span>'
    if badges != EXPECTED or players != 1:
        raise ValueError(f"Expected one overview and three workflow links, got {players} and {badges}")
    body = md.renderer.render(tokens, md.options, {})
    body = body.replace("<table>", '<div class="scroll" role="region" aria-label="Table" tabindex="0"><table>')
    body = body.replace("</table>", "</table></div>")
    return body.replace('<div class="math block">', '<div class="math block" tabindex="0">')


class Targets(HTMLParser):
    def __init__(self, html: str):
        super().__init__()
        self.ids, self.urls = set(), []
        self.math = 0
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if values.get("id"):
            self.ids.add(values["id"])
        if tag == "math":
            self.math += 1
        for key in ("href", "src", "poster"):
            if key in values and tag != "track":
                self.urls.append(values[key])


def check(html: str, check_pages: bool) -> None:
    preview = Targets(html)
    episodes = json.loads((ROOT / "video/series/manifest.json").read_text(encoding="utf-8"))
    wanted = [f"{HOME}?episode={item['id']}#series" for item in episodes]
    links = [url for url in preview.urls if "?episode=" in url]
    if links != wanted or len(links) != 9 or not preview.math:
        raise ValueError("Missing math or incorrect section-film links")
    fragments = {}
    stale = set()
    files = set()
    for url in preview.urls:
        u = urlsplit(url)
        if u.scheme:
            continue
        if not u.path:
            if u.fragment not in preview.ids:
                raise ValueError(f"Missing README anchor {url}")
            continue
        target = (OUTPUT.parent / unquote(u.path)).resolve()
        if not target.is_relative_to(ROOT) or not target.is_file():
            raise FileNotFoundError(target)
        files.add(target)
        if u.fragment and target.suffix == ".html":
            if target not in fragments:
                fragments[target] = Targets(target.read_text(encoding="utf-8")).ids
            if u.fragment not in fragments[target]:
                stale.add(u.fragment)
        lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", u.fragment)
        if lines:
            start, end = lines.groups()
            if not 1 <= int(start) <= int(end or start) <= len(target.read_text("utf-8").splitlines()):
                raise ValueError(f"Invalid source range {url}")
        if u.fragment.startswith("page=") and not 1 <= int(u.fragment[5:]) <= (10 if u.path.endswith("guide.pdf") else 70):
            raise ValueError(f"Invalid PDF page {url}")
    if stale:
        message = "Rebuild Pages to resolve " + ", ".join(sorted(stale))
        if check_pages:
            raise ValueError(message)
        print("WARNING", message)
    print(f"Checked {len(files)} local files, {len(links)} episode links, "
          f"{preview.math} MathML expressions and {len(EXPECTED)} workflow destinations")


STYLE = """
:root { color-scheme: light dark; --bg:#fff; --ink:#1f2328; --muted:#59636e; --line:#d1d9e0;
  --soft:#f6f8fa; --link:#0969da; --accent:#12665e; --label:#d7f5ee }
@media (prefers-color-scheme:dark) {
  :root { --bg:#0d1117; --ink:#e6edf3; --muted:#a7b2bf; --line:#3d444d;
    --soft:#151b23; --link:#79c0ff; --accent:#7ee7d2; --label:#123c38 }
}
* { box-sizing:border-box }
body { margin:0; background:var(--bg); color:var(--ink); font:16px/1.55 -apple-system,
  BlinkMacSystemFont,"Segoe UI",sans-serif; overflow-wrap:anywhere }
a { color:var(--link); text-decoration-thickness:1px; text-underline-offset:.16em }
a:hover { text-decoration-thickness:2px }
:focus-visible { outline:3px solid var(--link); outline-offset:3px }
header { background:var(--soft); border-bottom:1px solid var(--line); font-size:.9rem }
nav,main { margin:auto; max-width:1012px }
nav { display:flex; align-items:center; flex-wrap:wrap; gap:10px 20px; padding:15px 20px }
nav strong { border-radius:6px; background:var(--label); color:var(--accent); padding:3px 10px }
nav span { color:var(--muted); margin-right:auto }
main { margin:24px auto 60px; border:1px solid var(--line); border-radius:10px }
aside { display:flex; flex-wrap:wrap; gap:5px 20px; padding:13px 28px;
  font-size:.85rem; border-bottom:1px solid var(--line); color:var(--muted) }
aside strong { color:var(--ink); margin-right:auto }
article { padding:26px 32px 38px }
h1,h2 { margin:1.35em 0 .65em; font-weight:600; line-height:1.25;
  letter-spacing:-.02em; border-bottom:1px solid var(--line); padding-bottom:.32em }
h1 { margin:0 0 .42em; font-size:2em }
h2 { font-size:1.48em }
h1+p { color:var(--muted); font-size:1.09em }
p { margin:0 0 1em }
video { display:block; width:100%; height:auto; aspect-ratio:16/9; background:#080e12; border-radius:7px }
img { max-width:100%; height:auto; display:block }
details { margin:1rem 0 }
summary { font-weight:600; cursor:pointer; padding:.45em 0 }
.scroll,.math.block,pre { max-width:100%; overflow:auto; margin:1rem 0; padding:1px }
table { border-collapse:collapse; width:100%; font-size:.93rem; min-width:38rem }
th,td { border:1px solid var(--line); padding:8px 13px; text-align:left; vertical-align:top }
thead,tr:nth-child(even) { background:var(--soft) }
#watch-by-section~.scroll:nth-of-type(1) td:first-child { white-space:nowrap }
details table td { width:50% }
math { font-family:"Cambria Math","STIX Two Math",math }
.math.block { padding:12px 8px; font-size:1.14em }
math[display=block] { margin:0 auto; width:max-content }
code,.workflow { background:var(--soft); border-radius:5px; padding:2px 6px; font-size:.9em }
.workflow { display:inline-block; border:1px solid var(--line); margin-bottom:4px }
pre { background:var(--soft); padding:16px; border-radius:6px }
pre code { padding:0 }
@media (max-width:1040px) { main { margin:0 auto; border:0 } }
@media (max-width:650px) {
  article { padding:22px 16px }
  nav,aside { padding:12px 16px; font-size:.81rem }
  nav span { order:3; width:100% }
  nav a { margin-left:auto }
  h1 { font-size:1.65rem }
  h2 { font-size:1.32rem }
  .math.block { font-size:1em }
}
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-pages", action="store_true", help="require every Pages fragment")
    args = parser.parse_args()
    source = (ROOT / "README.md").read_text(encoding="utf-8")
    title = escape(source.splitlines()[0].removeprefix("# "))
    html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="robots" content="noindex">
<title>Local README preview · {title}</title>
<style>{STYLE}</style>
</head>
<body>
<header><nav aria-label="Preview">
<strong>Local preview</strong><span>Siyuan-chat / market-crash-reachability</span>
<a href="{HOME}">Research homepage →</a>
</nav></header>
<main>
<aside><strong>README.md</strong>
<span>Local Markdown, MathML and video. Workflow links omit live status.</span></aside>
<article>
{article(source)}</article>
</main>
</body>
</html>
"""
    check(html, args.check_pages)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(html, encoding="utf-8", newline="\n")
    print(OUTPUT.relative_to(ROOT))


if __name__ == "__main__":
    main()
