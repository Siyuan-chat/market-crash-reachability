"""Offline regression checks. Run python -B site/test_site.py after site/build.py."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from html.parser import HTMLParser
import json
import math
from pathlib import Path
import re
import struct
import unittest
from urllib.parse import parse_qsl, unquote, urljoin, urlsplit


ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "build" / "pages"
SERIES = ROOT / "video" / "series"
BASE = "https://siyuan-chat.github.io/market-crash-reachability/"
REPO = "https://github.com/Siyuan-chat/market-crash-reachability"
TITLE = "When Can Markets Crash Without News?"
FILM = "When-Can-Markets-Crash-Without-News.mp4"
IDS = [f"{n:02}" for n in range(9)]
PAGES = [21, 1, 3, 6, 9, 12, 16, 18, 20]
FURTHER = {"BucciEtAl2019", "KimRhee1997"}
TEX = REPO + "/blob/main/paper/"
BIB = """@unpublished{Ye2026MarketCrash,
  author = {Ye, Siyuan},
  title  = {When Can Markets Crash Without News?},
  year   = {2026},
  month  = dec,
  note   = {Final manuscript, 16 December 2026},
  url    = {https://github.com/Siyuan-chat/market-crash-reachability/blob/main/paper/paper.pdf}
}"""


@lru_cache(maxsize=128)
def read(path):
    return path.read_text(encoding="utf-8")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def unique(items):
    return len(items) == len(set(items))


class Page(HTMLParser):
    """Keep visible link text separate from JSON, markup and code."""
    def __init__(self, html):
        super().__init__()
        self.ids, self.urls, self.links, self.times = [], [], [], []
        self.meta, self.scripts, self.tags = {}, {}, Counter()
        self.downloads = []
        self.catalog, self.sections, self._section = [], {}, None
        self.words, self._link, self._script = [], None, None
        self.feed(html)
        self.close()
        self.text = " ".join("".join(self.words).split())

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        self.tags[tag] += 1
        if "id" in a:
            self.ids.append(a["id"])
        if tag == "section" and a.get("id"):
            self._section = a["id"]
            self.sections[self._section] = []
        if tag == "a" and self._section:
            self.sections[self._section].append(a.get("href"))
        if tag == "a" and "data-episode" in a:
            self.catalog.append(a)
        if tag == "meta":
            self.meta[a.get("name") or a.get("property")] = a.get("content")
        if "data-time" in a:
            self.times.append(int(a["data-time"]))
        for key in ("href", "src", "poster", "data-video", "data-poster", "data-track"):
            if key in a:
                self.urls.append(a[key] or "")
        if tag == "a" and "href" in a:
            if "download" in a:
                self.downloads.append(a["href"])
            self._link = (a["href"], [])
        if tag == "img" and self._link:
            self._link[1].append(a.get("alt", ""))
        if tag == "script":
            self._script = a.get("id", "")
            self.scripts[self._script] = ""
        if tag in ("p", "li", "div", "td", "section", "br", "h1", "h2", "h3"):
            self.words.append(" ")

    def handle_data(self, data):
        if self._script is not None:
            self.scripts[self._script] += data
        else:
            self.words.append(data)
            if self._link:
                self._link[1].append(data)

    def handle_endtag(self, tag):
        if tag == "section":
            self._section = None
        if tag == "script":
            self._script = None
        if tag == "a" and self._link:
            href, words = self._link
            self.links.append((href, " ".join("".join(words).split())))
            self._link = None


def destination(owner, url):
    """Resolve like a browser under the project subpath, before checking file existence."""
    if not url.strip() or url == "#" or "\\" in url:
        raise ValueError(f"Empty or malformed link {url!r}")
    parsed = urlsplit(urljoin(BASE + owner, url))
    if parsed.scheme != "https":
        raise ValueError(f"Unexpected scheme in {url}")
    base = urlsplit(BASE)
    if parsed.netloc != base.netloc:
        return None
    path = unquote(parsed.path)
    if not path.startswith(base.path) or ".." in path.split("/") or "\\" in path:
        raise ValueError(f"Outside the project {url}")
    name = path[len(base.path):] or "index.html"
    pairs = parse_qsl(parsed.query, keep_blank_values=True, strict_parsing=True) if parsed.query else []
    query = dict(pairs)
    fragment = unquote(parsed.fragment)
    if re.fullmatch(r"series/0[0-8]/(film\.mp4|poster\.jpg|English\.(srt|vtt))", name) and pairs:
        if pairs != [("v", digest(SITE / name)[:8])]:
            raise ValueError(f"Stale episode URL {url}")
        return name, query, fragment
    if name in {FILM, "Cover.png", "app.js", "english.vtt"} and pairs == [("v", "fb08363d")]:
        return name, query, fragment
    if pairs:
        if name != "index.html" or len(query) != len(pairs):
            raise ValueError(f"Invalid query {url}")
        if (set(query) == {"t"} or (set(query) == {"t","cut"} and query["cut"] == "200" and query["t"] in {"140","160"})) and fragment == "film":
            if not query["t"].isdigit() or not 0 <= int(query["t"]) < 200:
                raise ValueError(f"Bad overview time {url}")
        elif set(query) == {"schedule", "cents", "asset"} and fragment == "trades":
            if (query["schedule"] not in ("overlap","sequential") or query["cents"] not in ("2","20")
                    or query["asset"] not in ("A","B","C")):
                raise ValueError(f"Bad experiment link {url}")
        elif set(query) in ({"episode"}, {"episode", "at"}) and fragment == "series":
            if query["episode"] not in IDS or ("at" in query and
                    not re.fullmatch(r"\d+(?:\.\d+)?", query["at"])):
                raise ValueError(f"Invalid episode {url}")
        else:
            raise ValueError(f"Unknown player link {url}")
    if name.endswith(".pdf") and fragment and (not re.fullmatch(r"page=(?:[1-9]|[1-6]\d|70)", fragment) or
            (name.endswith("guide.pdf") and int(fragment[5:]) > 10)):
        raise ValueError(f"Bad PDF fragment {url}")
    return name, query, fragment


class URLTests(unittest.TestCase):
    def test_subpath_and_fragments(self):
        self.assertEqual(destination("episode-03.html", "index.html?episode=03&at=1.25#series"),
                         ("index.html", {"episode": "03", "at": "1.25"}, "series"))
        self.assertEqual(destination("transcript.html", "./?t=79#film"),
                         ("index.html", {"t": "79"}, "film"))
        self.assertEqual(destination("index.html", "paper.pdf#page=70"), ("paper.pdf", {}, "page=70"))
        self.assertEqual(destination("nested/page.html", "../series/05/English.vtt"),
                         ("series/05/English.vtt", {}, ""))
        self.assertEqual(destination("index.html", "#cite"), ("index.html", {}, "cite"))
        self.assertEqual(Page('<a href="?episode=01&amp;at=2#series">Go</a>').urls,
                         ["?episode=01&at=2#series"])

    def test_bad_links(self):
        for link in ("", "#", "/paper.pdf", "../escape", "%2e%2e/escape", "paper.pdf#page=0",
                     "paper.pdf#page=71", "guide.pdf#page=11", "?episode=9#series", "?episode=00&episode=01#series",
                     "?episode=03&at=-1#series", "?at=2#series", "?t=200#film", "?t=160&cut=bad#film", "?t=0#series"):
            with self.subTest(link=link), self.assertRaises(ValueError):
                destination("index.html", link)


class PublishedSite(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (SITE / "index.html").is_file():
            raise FileNotFoundError("Run python site/build.py before testing the generated site")
        cls.files = {p.relative_to(SITE).as_posix() for p in SITE.rglob("*") if p.is_file()}
        cls.pages = {name: Page(read(SITE / name)) for name in cls.files if name.endswith(".html")}
        cls.home = cls.pages["index.html"]
        cls.entries = json.loads(read(SERIES / "manifest.json"))
        cls.refs = json.loads(read(SERIES / "references.json"))
        cls.readme = read(ROOT / "README.md")
        cls.bibliography = read(ROOT / "paper" / "references.bib")
        cls.tex = {f"{file}#L{n}": line for file in ("paper.tex", "supplement.tex")
                   for n, line in enumerate(read(ROOT / "paper" / file).splitlines(), 1)}
        cls.durations = {r["id"]: r["duration_seconds"] for r in cls.entries}

    def check_repo_link(self, url):
        parts = urlsplit(url)
        path = unquote(parts.path)
        if parts.scheme:
            match = re.match(re.escape(REPO) + r"/(?:blob|tree)/main/", url)
            if not match:
                return
            path = unquote(urlsplit(url[match.end():]).path)
        target = (ROOT / (path or "README.md")).resolve()
        self.assertTrue(target.is_relative_to(ROOT) and target.exists(), url)
        anchor = unquote(parts.fragment)
        if not anchor:
            return
        if target.suffix == ".pdf":
            destination("index.html", target.name + "#" + anchor)
        elif target.suffix == ".md":
            source = read(target)
            headings = {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                        for h in re.findall(r"^#+ (.+)$", source, re.M)}
            self.assertTrue(anchor in headings or f'id="{anchor}"' in source, url)
        else:
            lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", anchor)
            self.assertIsNotNone(lines, url)
            start, end = lines.groups()
            self.assertTrue(1 <= int(start) <= int(end or start) <= len(read(target).splitlines()), url)

    def check_target(self, owner, url):
        target = destination(owner, url)
        if target is None:
            self.check_repo_link(url)
            return
        name, query, fragment = target
        self.assertIn(name, self.files, url)
        if "at" in query:
            self.assertLess(float(query["at"]), self.durations[query["episode"]], url)
        if fragment and not name.endswith(".pdf"):
            self.assertIn(fragment, self.pages[name].ids, url)

    def test_all_html_links(self):
        for name, page in self.pages.items():
            duplicates = [key for key, count in Counter(page.ids).items() if count > 1]
            self.assertFalse(duplicates, (name, duplicates))
            self.assertTrue(all(page.ids), name)
            for url in page.urls:
                with self.subTest(page=name, url=url):
                    self.check_target(name, url)
        self.assertTrue({"film", "series", "episodes", "prior-work", "trades", "activity", "bound", "network",
                         "distance", "framework", "open", "resources", "cite"} <= set(self.home.ids))

    def test_readers(self):
        self.assertIn("paper.html", self.home.urls)
        self.assertIn("guide.html", self.home.urls)
        for name, page in self.pages.items():
            for url, _ in page.links:
                if urlsplit(url).path in ("paper.pdf", "guide.pdf"):
                    self.assertIn(url, page.downloads, name)
        numbers = json.loads(read(ROOT / "site/article-index.json"))["numbers"]
        self.assertEqual(len(numbers), 272)
        for slug, total, links in (("paper", 70, 473), ("guide", 10, 15)):
            paged = self.pages[slug + ".html"]
            flow = self.pages[slug + "-flow.html"]
            self.assertEqual(set(paged.sections), {f"page-{i+1}" for i in range(total)})
            self.assertEqual(sum(map(len, paged.sections.values())), links)
            for page in (paged, flow):
                self.assertFalse({"iframe", "object", "embed"} & page.tags.keys())
                self.assertIn(slug + ".pdf", page.downloads)
                self.assertIn("symbols.js", page.urls)
                if slug == "paper":
                    self.assertFalse(set(numbers) - set(page.ids))
            self.assertEqual(paged.scripts["glossary"], flow.scripts["glossary"])
            self.assertEqual(paged.scripts["pagination"], flow.scripts["pagination"])
            self.assertLessEqual(set(json.loads(paged.scripts["pagination"])), set(paged.ids))
            self.assertGreater(flow.tags["math"], 500)
        self.assertEqual(self.pages["guide-flow.html"].tags["dt"], 182)
        self.assertEqual(self.pages["paper-flow.html"].tags["table"], 8)

    def test_symbol_definitions(self):
        rows = json.loads(self.pages["paper.html"].scripts["glossary"])
        groups = {"sym:" + row[2] for row in rows}
        self.assertEqual(len(groups), 25)
        self.assertLessEqual(groups, set(self.pages["guide-flow.html"].ids))
        self.assertTrue(all(text.strip() and 1 <= start <= end <= 70
                            for _, text, _, start, end in rows))
        defaults = {letter for letter, _, _, a, b in rows if (a, b) == (1, 70)}
        for slug, minimum in (("paper", 9400), ("guide", 2200)):
            html = read(SITE / (slug + ".html"))
            letters = re.findall(r'data-var="\w+">([^<]+)</text>', html)
            letters += re.findall(r'data-letter="([^"]+)"', html)
            self.assertGreater(len(letters), minimum)
            self.assertFalse(set(letters) - defaults - {"µ", "∆"})
            self.assertNotIn('data-var="bf">A</text>', html)

    def test_metadata_and_citation(self):
        for name, record, doi in (
            ("SSRN", "https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7622079", "10.2139/ssrn.7622079"),
            ("Zenodo", "https://zenodo.org/records/25283195", "10.5281/zenodo.25283195"),
        ):
            with self.subTest(repository=name):
                self.assertIn(f"[{name}]({record})", self.readme)
                self.assertIn((record, f"{name} ↗"), self.home.links)
                self.assertIn(f"[{doi}](https://doi.org/{doi})", self.readme)
                self.assertIn(f"https://doi.org/{doi}", self.home.sections["resources"])
        self.assertEqual(read(SITE / "paper.bib").strip(), BIB)
        self.assertEqual(self.readme.count(BIB), 1)
        self.assertEqual("".join(self.home.words).count(BIB), 1)
        self.assertIn("paper.bib", self.home.urls)
        self.assertIn(BASE, self.home.urls)
        for key, expected in {
            "citation_title": TITLE, "citation_author": "Siyuan Ye",
            "citation_publication_date": "2026/12/16", "citation_pdf_url": BASE + "paper.pdf",
            "citation_fulltext_html_url": BASE + "paper.html",
            "og:title": TITLE, "og:url": BASE, "og:image": BASE + "share.png",
            "twitter:card": "summary_large_image", "twitter:image": BASE + "share.png",
        }.items():
            self.assertEqual(self.home.meta[key], expected)
        for key in ("description", "og:image:alt", "twitter:image:alt"):
            self.assertTrue(self.home.meta[key].strip())
        self.assertEqual(struct.unpack(">II", (SITE / "share.png").read_bytes()[16:24]), (1200, 630))
        self.assertEqual(digest(SITE / "paper.pdf"),
                         "1c3a4d71dd98afd64fb7f389c91cc6cef69ee859c25b766616e093ae26ec195f")

        for name in ('paper.pdf', 'guide.pdf', 'source.zip'):
            self.assertIn(name, self.home.urls)
            self.assertEqual(digest(SITE / name), digest(ROOT / 'paper' / name))
        self.assertIn('Final manuscript R03', self.home.text)
        self.assertIn('paper.html#thm:critical', self.pages['episode-04.html'].urls)
        self.assertIn('paper.html#tab:distance', self.pages['episode-07.html'].urls)
        self.assertIn('paper.html#eq:open-coverage-bracket', self.pages['episode-08.html'].urls)
        self.assertIn('paper.html#thm:two', self.pages['episode-08.html'].urls)

    def test_overview_and_experiments(self):
        self.assertEqual(self.home.tags["video"], 1)
        self.assertEqual(self.home.times, [0, 16, 43, 70, 102, 140, 160, 174])
        folder = ROOT / "video" / "overview180"
        self.assertEqual(digest(SITE / FILM), "fb08363d625443def1545c2e8967107e2454b83127ba246a1b0a83429dc66cdf")
        for asset in (FILM, "Cover.png", "app.js", "english.vtt"):
            self.assertIn(asset + "?v=fb08363d", self.home.urls)
        for asset in (FILM, "Cover.png", "English.vtt"):
            self.assertEqual(digest(SITE / (asset if asset != "English.vtt" else "english.vtt")),
                             digest(folder / asset))
        timings = json.loads(read(folder / "timing.json"))
        self.assertEqual(timings["frames"] / timings["fps"], 200)
        for name in ("transcript.html", "derivations.html"):
            times = [int(q["t"]) for url in self.pages[name].urls
                     if (q := dict(parse_qsl(urlsplit(url).query))) and "t" in q]
            self.assertEqual(times, [row["start"] for row in timings["chapters"]])
            self.assertEqual(times, self.home.times)
        prices = json.loads(self.home.scripts["price-data"])
        self.assertEqual(set(prices), {"sequential", "overlap"})
        for trials in prices.values():
            self.assertEqual(set(trials), {"2", "20"})
            for orders in trials.values():
                self.assertEqual(len(orders), 2)
                for curves in orders:
                    self.assertEqual(len(curves), 3)
                    for curve in curves:
                        self.assertEqual(len(curve), 541)
                        self.assertEqual(curve[0], 1)
                        self.assertTrue(all(math.isfinite(x) and x > 0 for x in curve))
        self.assertEqual(len(json.loads(self.home.scripts["prefix-data"])), 10)

    def test_readme_and_prologue(self):
        for url in re.findall(r"\]\(([^)\s]*)\)", self.readme):
            with self.subTest(url=url):
                self.assertTrue(url.strip())
                if url.startswith(BASE):
                    self.check_target("index.html", url)
                else:
                    self.check_repo_link(url)
        self.assertEqual(self.readme.count("https://github.com/user-attachments/assets/"), 1)
        times = ["?t=" + str(t) + ("&cut=200" if t in (140, 160) else "") + "#film" for t in self.home.times]
        self.assertEqual(re.findall(r"\?t=[^)]*#film", self.readme), times)
        self.assertIn("3:20", self.readme)
        self.assertIn(f"](video/overview180/Cover.png)]({BASE}#film)", self.readme)
        self.assertIn("docs/RELATED_WORK.md", self.readme)
        self.assertIn("docs/RESULTS_AND_EVIDENCE.md", self.readme)
        evidence = read(ROOT / "docs" / "RESULTS_AND_EVIDENCE.md")
        for key in ("Area", "Aggregate", "Endpoint", "Distance"):
            self.assertIn(f"formal/Final/{key}.lean", self.readme)
            self.assertIn(f"formal/Final/{key}.lean", evidence)
        for workflow in ("paper", "lean", "pages"):
            url = f"{REPO}/actions/workflows/{workflow}.yml"
            self.assertIn(f"]({url}/badge.svg)]({url})", self.readme)
            self.assertTrue((ROOT / ".github" / "workflows" / f"{workflow}.yml").is_file())
        self.assertEqual(re.findall(r"\?episode=(\d\d)#series", self.readme), IDS)
        prologue = {"Romer1993", "GennotteLeland1990", "ObizhaevaWang2013", "Gatheral2010"}
        self.assertEqual(set(self.entries[0]["source_refs"]), prologue)
        for ref in self.refs:
            if ref["id"] in prologue:
                label = ref["short"].replace("&", "and")
                self.assertIn(f"[{label}]({ref['url']})", self.readme)
                self.assertIn((ref["url"], label), self.home.links)

    def test_source_attribution(self):
        source = self.pages["sources.html"]
        guide = read(ROOT / "docs" / "RELATED_WORK.md")
        ids = [ref["id"] for ref in self.refs]
        self.assertTrue(unique(ids))
        self.assertEqual(len(ids), 16)
        self.assertEqual({r["id"] for r in self.refs if not r["cited_in_paper"]}, FURTHER)
        for r in self.refs:
            key = r["id"]
            with self.subTest(key=key):
                self.assertEqual(key, r["bibkey"])
                self.assertRegex(self.bibliography, r"(?m)^@\w+\{" + re.escape(key) + ",")
                locations = [i for i, line in self.tex.items() if any(
                    key in keys.split(",") for keys in re.findall(r"\\cite\{([^}]+)\}", line))]
                self.assertEqual(locations, r["paper_locations"])
                self.assertEqual(bool(locations), r["cited_in_paper"])
                role = "Exchange rules" if key == "JPX2026" else (
                    "Further reading" if key in FURTHER else "Cited in the paper")
                self.assertEqual(r["role"], role)
                self.assertEqual(r["episode_ids"], [e["id"] for e in self.entries if key in e["source_refs"]])
                self.assertTrue(r["episode_ids"])
                links = source.sections[key]
                self.assertIn(r["url"], links)
                for n in locations + [r["connection_line"]]:
                    self.assertIn(TEX + str(n), links)
                for number in r["episode_ids"]:
                    self.assertIn(f"index.html?episode={number}#series", links)
                self.assertEqual(guide.count(f'id="{key}"'), 1)
                for field in ("short", "title", "authors", "venue", "evidence_location", "claim", "connection"):
                    self.assertTrue(r[field].strip())
                    self.assertIn(r[field], guide)
                    self.assertIn(r[field], source.text)
                self.assertIn(r["url"], guide)

    def test_episode_directory_and_media(self):
        self.assertEqual([e["id"] for e in self.entries], IDS)
        self.assertEqual([e["section"] for e in self.entries], ["Prologue"] + [f"§{i}" for i in range(1, 9)])
        self.assertEqual([e["paper_page"] for e in self.entries], PAGES)
        self.assertEqual([card["data-episode"] for card in self.home.catalog], IDS)
        for code in ("threshold.py", "contrast.py"):
            self.assertEqual(digest(SITE / (code + ".txt")), digest(ROOT / "video" / code))
        expected = {"threshold.py.txt", "contrast.py.txt", "index.html", "sources.html", "transcript.html", "derivations.html",
                    FILM, "Cover.png", "english.vtt", "app.js", "screen.css", "reading.css",
                    "experiments.css", "experiments.js", "mark.svg", "paper.pdf", "guide.pdf", "source.zip", "paper.bib", "share.png"}
        for e, card in zip(self.entries, self.home.catalog):
            number = e["id"]
            with self.subTest(episode=number):
                self.assertEqual(card["href"], f"index.html?episode={number}#series")
                self.assertIn(e["title"], self.home.text)
                self.assertIn(e["earlier_work"], self.home.text)
                self.assertIn(e["in_this_paper"], self.home.text)
                self.assertIn(f"[{e['title']}]({BASE}?episode={number}#series)", self.readme)
                row = next(line for line in self.readme.splitlines() if f"?episode={number}#series" in line)
                self.assertIn(f"{BASE}paper.html#{e['paper_label']}", row)
                query_string = "?schedule=sequential&cents=2&asset=B" if number == "03" else ""
                self.assertEqual(query_string.lstrip("?"),e.get("experiment_query",""))
                self.assertIn(BASE + query_string + "#" + e["experiment_anchor"], row)
                self.assertIn("key-"+number, self.home.ids)
                self.assertIn(e["key_result"],self.home.text)
                if number=="08":
                    self.assertTrue({"cor:at-most-n-minus-one","thm:two"}<=set(e["evidence_labels"]))
                self.assertEqual(float(card["data-length"]), round(e["duration_seconds"]))
                self.assertTrue(50 <= e["duration_seconds"] <= 70)
                self.assertEqual(e["frame_count"], round(24 * e["duration_seconds"]))
                self.assertEqual(e["sha256"], e["file_hashes"]["mp4"])
                for k, filename in {"mp4": "film.mp4", "poster": "poster.jpg",
                                    "captions": "English.vtt", "srt": "English.srt"}.items():
                    path = f"series/{number}/{filename}"
                    expected.add(path)
                    self.assertEqual(path, "series/" + e[k])
                    self.assertIn(path + "?v=" + e["file_hashes"][k][:8], self.home.urls)
                    self.assertEqual(digest(SITE / path), e["file_hashes"][k])
                for attr, key in (("video", "mp4"), ("poster", "poster"), ("track", "captions")):
                    self.assertEqual(card[f"data-{attr}"], "series/" + e[key] + "?v=" + e["file_hashes"][key][:8])
                transcript = f"episode-{number}.html"
                expected.add(transcript)
                self.assertIn(transcript, self.home.urls)
        from article import READER_FILES
        self.assertEqual(self.files, expected | READER_FILES)

    def test_series_clarifications(self):
        self.assertIn("no binding session constraints or intermediate price equalities",
                      self.pages["derivations.html"].text)
        notes = [(url, title) for url, title in self.home.links
                 if title in ("Source notes", "Paper evidence")]
        self.assertEqual(len(notes), 18)
        self.assertIn(("sources.html#BucciEtAl2019", "Source notes"), notes[10:12])
        self.assertIn(("paper.html#thm:exact-critical", "Paper evidence"), notes[10:12])
        for page in (self.home, self.pages["episode-05.html"]):
            self.assertIn("no intermediate price equality or session rule binds", page.text)
            self.assertNotIn("square-root law requires", page.text)
        self.assertIn("this nine-transfer sequence", self.entries[6]["key_result"])
        self.assertIn("close day two at or above its opening price", self.entries[8]["key_result"])

    def test_timed_evidence(self):
        refs = {r["id"]: r for r in self.refs}
        labels = {name: i for i, line in self.tex.items()
                  for name in re.findall(r"\\label\{([^}]+)\}", line)}
        for e in self.entries:
            number = e["id"]
            with self.subTest(episode=number):
                query_string = "?" + e["experiment_query"] if e.get("experiment_query") else ""
                transcript = self.pages[f"episode-{number}.html"]
                timing = json.loads(read(SERIES / e["timing"]))
                self.assertEqual(timing["frames"], e["frame_count"])
                self.assertTrue(unique(e["source_refs"]))
                self.assertTrue(e["source_refs"])
                self.assertEqual(set(e["source_refs"]), {k for shot in e["shots"] for k in shot["source_refs"]})
                self.assertEqual(len(e["shots"]), 5)
                self.assertEqual(len(timing["starts"]), 5)
                self.assertEqual(timing["starts"], sorted(set(timing["starts"])))
                self.assertEqual(timing["starts"][0], 0)
                times = []
                for url in transcript.urls:
                    query = dict(parse_qsl(urlsplit(url).query))
                    if "at" in query:
                        self.assertEqual(query["episode"], number)
                        times.append(float(query["at"]))
                self.assertEqual(len(times), 5)
                for i, shot in enumerate(e["shots"]):
                    self.assertAlmostEqual(times[i], timing["starts"][i] / 24, delta=.001)
                    self.assertIn(shot["heading"], transcript.text)
                    for key in shot["source_refs"]:
                        self.assertIn(refs[key]["url"], transcript.urls)
                        self.assertIn("sources.html#" + key, transcript.urls)
                for key in [e["paper_label"], *e["evidence_labels"]]:
                    self.assertIn(key, labels)
                    self.assertIn(TEX + str(labels[key]), transcript.urls)
                    self.assertIn("paper.html#" + key, transcript.urls)
                self.assertIn("paper.html#" + e["paper_label"], transcript.urls)
                self.assertIn("index.html" + query_string + "#" + e["experiment_anchor"], transcript.urls)


if __name__ == "__main__":
    unittest.main(verbosity=2)
