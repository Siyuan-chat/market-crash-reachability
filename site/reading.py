"""Build script-free reading pages from the film's two Markdown documents."""
import re
import shutil
from html import escape
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit

from latex2mathml.converter import convert
from markdown_it import MarkdownIt
from markdown_it.token import Token
from mdit_py_plugins.dollarmath import dollarmath_plugin
from mdit_py_plugins.footnote import footnote_plugin


SITE = "https://siyuan-chat.github.io/market-crash-reachability/"
BLOB = "https://github.com/Siyuan-chat/market-crash-reachability/blob/main/"
CHAPTER = re.compile(r"^((\d+:[0-5]\d)(?:[–-]\d+:[0-5]\d)?)\s+(?:·\s+)?")


def mathml(tex: str, options: dict) -> str:
    """Allow a line break between separate, widely spaced equations."""
    if not options["display_mode"]:
        return convert(tex)
    parts = re.split(r"(?<=,)\s*\\qquad\b\s*|\s*\\quad\s*(?=\\Longrightarrow)", tex)
    return "".join(convert(part, display="block") for part in parts)


def source_url(root: Path, href: str) -> str:
    if href.startswith("#") or urlsplit(href).scheme:
        return href
    url = urljoin(BLOB + "video/", href)
    if not url.startswith(BLOB):
        raise ValueError(f"Link outside repository: {href}")
    path = root / unquote(urlsplit(url[len(BLOB):]).path)
    if not path.is_file():
        raise FileNotFoundError(path)
    return url


def chapter_link(heading: Token, inline: Token) -> int:
    # Preserve any emphasis, links and mathematics after the timestamp.
    if not inline.children or inline.children[0].type != "text":
        raise ValueError(f"Missing chapter time: {inline.content}")
    first = inline.children[0]
    match = CHAPTER.match(first.content)
    if not match:
        raise ValueError(f"Missing chapter time: {inline.content}")
    stamp, start = match.groups()
    minutes, remainder = map(int, start.split(":"))
    seconds = minutes * 60 + remainder
    heading.attrSet("id", f"t{seconds}")
    first.content = first.content[match.end():]
    link = (f'<a class="cue" href="index.html?t={seconds}#film" '
            f'aria-label="Watch {stamp} in the film">{stamp}</a> ')
    inline.children.insert(0, Token("html_inline", "", 0, content=link))
    return seconds


def article(root: Path, source: str) -> str:
    md = (MarkdownIt("commonmark", {"html": False})
          .enable("table")
          .use(footnote_plugin)
          .use(dollarmath_plugin, renderer=mathml))
    tokens = md.parse(source)
    starts = []
    for i, token in enumerate(tokens):
        if token.type == "heading_open" and token.tag == "h2":
            starts.append(chapter_link(token, tokens[i + 1]))
        for child in token.children or ():
            if child.type == "link_open":
                child.attrSet("href", source_url(root, child.attrGet("href")))
    if not starts or starts != sorted(set(starts)):
        raise ValueError(f"Expected increasing film chapter times, got {starts}")
    return md.renderer.render(tokens, md.options, {})


def reading_page(root: Path, filename: str, label: str, companion: str) -> str:
    source = (root / "video" / filename).read_text(encoding="utf-8")
    # The archived overview notes stay byte-identical. State both hypotheses
    # of Theorem 5.5 explicitly in the site's companion to the overview.
    if filename == "Derivations.md":
        source = source.replace("and no binding session rules, the [optimal small-target law]",
                                "and no binding intermediate price equalities or session rules, "
                                "the [optimal small-target law]")
    title = escape(source.splitlines()[0].removeprefix("# "))
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{label} · {title} · Siyuan Ye</title>
  <link rel="canonical" href="{SITE}{label.lower()}.html">
  <meta name="theme-color" content="#080e12">
  <link rel="icon" href="mark.svg">
  <link rel="stylesheet" href="screen.css">
  <link rel="stylesheet" href="reading.css">
</head>
<body>
<a class="skip" href="#main">Skip to the {label.lower()}</a>
<header class="wrap">
  <a class="identity" href="index.html"><img src="mark.svg" width="34" height="34" alt="">Market reachability</a>
  <nav aria-label="Related material">
    <a href="index.html#film">Film</a>
    <a href="{companion.lower()}.html">{companion}</a>
    <a href="paper.pdf">Paper PDF</a>
  </nav>
</header>
<main id="main" class="wrap">
  <p class="eyebrow"><span></span> Research film &nbsp; / &nbsp; {label}</p>
  <article>
{article(root, source)}  </article>
</main>
<footer class="wrap">
  <p>Siyuan Ye</p>
  <div class="links"><a href="#main">Back to top ↑</a>
    <a href="{BLOB}video/{filename}">Markdown source ↗</a></div>
</footer>
</body>
</html>
"""


def build_reading(root: Path, dist: Path) -> None:
    for filename, label, companion in (("Narration.md", "Transcript", "Derivations"),
                                       ("Derivations.md", "Derivations", "Transcript")):
        page = reading_page(root, filename, label, companion)
        (dist / f"{label.lower()}.html").write_text(page, encoding="utf-8", newline="\n")
    shutil.copyfile(root / "site" / "reading.css", dist / "reading.css")
