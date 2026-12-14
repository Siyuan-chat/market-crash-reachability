"""Build the public site from an allowlist and recompute all chart coordinates."""
import hashlib
import json
import re
import shutil
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VIDEO = ROOT / "video"
PAPER = ROOT / "submission/v22-triple-crash-criteria"
DIST = ROOT / "build/site"
FILM = "When-Can-Markets-Crash-Without-News.mp4"
PDF = "V22_R7_Final.pdf"
sys.path.insert(0, str(VIDEO))
from flow_curves import overlap


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trajectories(report):
    # Retain every fourth sample of each computed trajectory, including both ends.
    tests = report["math"]["derivations"]["continuous_orders"]["tests"]
    data = {}
    for cents in (20, 2):
        pair = []
        for rev in (False, True):
            z = cents / 100
            run = overlap(rev, z)
            end = next(t for t in tests if t["z"] == z and t["reverse"] == rev)
            np.testing.assert_allclose(run["price"][-1], end["price"], atol=1e-10, rtol=0)
            np.testing.assert_allclose(run["area"][-1], end["area"], atol=1e-10, rtol=0)
            assert np.max(np.abs(run["X"][-1])) < 1e-13
            prices = run["price"][::4].T
            assert prices.shape == (3, 541) and np.all(prices > 0)
            np.testing.assert_array_equal(prices[:, -1], run["price"][-1])
            pair.append(prices.round(10).tolist())
        data[str(cents)] = pair
    return json.dumps(data, allow_nan=False, separators=(",", ":"))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    report = json.loads((VIDEO / "verification.json").read_text("utf-8"))
    paper_hash = digest(PAPER / PDF)
    assert paper_hash + "  " + PDF in (PAPER / "V22_R7_Final_PDF_BUILD.txt").read_text("utf-8")
    assert digest(PAPER / "V22_R7_Final_Full.tex") == report["repository"]["scientific_source_sha256"]
    for name in (FILM, "Cover.png", "English.srt", "timing.json"):
        assert digest(VIDEO / name) == report["assets"][name]["sha256"], name
    page = (HERE / "index.html").read_text("utf-8")
    timings = json.loads((VIDEO / "timing.json").read_text("utf-8"))
    times = [int(v) for v in re.findall(r'data-time="(\d+)"', page)]
    assert times == sorted(set(times)) and times[0] == 0
    assert set(times) <= {t["start"] / 24 for t in timings}
    assert timings[-1]["end"] == 188 * 24
    assert '#film' in page and page.count('<video ') == 1
    for name in re.findall(r'https://github.com/Siyuan-chat/market-crash-reachability/blob/main/([^"#?]+)', page):
        assert (ROOT / name).is_file(), name
    data = '<script type="application/json" id="price-data">' + trajectories(report) + '</script>'
    page = page.replace("</body>", data + "\n</body>")
    captions = (VIDEO / "English.srt").read_text("utf-8")
    assert captions.count(" --> ") == report["captions"]["cues"]
    vtt = "WEBVTT\n\n" + re.sub(r"(\d\d:\d\d:\d\d),(\d{3})", r"\1.\2", captions)

    DIST.mkdir(exist_ok=True, parents=True)
    pinned = (VIDEO / FILM, VIDEO / "Cover.png", PAPER / PDF, HERE / "app.js",
              HERE / "screen.css", HERE / "mark.svg")
    for path in pinned:
        shutil.copyfile(path, DIST / path.name)
    (DIST / "index.html").write_text(page, encoding="utf-8", newline="\n")
    (DIST / "english.vtt").write_text(vtt, encoding="utf-8", newline="\n")
    assert {f.name for f in DIST.iterdir()} == {f.name for f in pinned} | {"index.html", "english.vtt"}
    for url in re.findall(r'(?:href|poster|src)="([^"]+)"', page):
        if not url.startswith(("https://", "#", "./")):
            assert (DIST / url).is_file(), url
    assert digest(DIST / FILM) == digest(VIDEO / FILM) and digest(DIST / PDF) == paper_hash
    print("PASS 8 files, 12 model price paths, %s chapters, captions and checksums" % len(times))


if __name__ == "__main__":
    main()
