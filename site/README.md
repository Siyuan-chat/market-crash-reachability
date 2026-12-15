# Research homepage

[Research page](https://siyuan-chat.github.io/market-crash-reachability/) · [Overview](../video/STATUS.md) · [Series production](../video/series/README.md) · [Prior work](../docs/RELATED_WORK.md)

Read the [complete manuscript](https://siyuan-chat.github.io/market-crash-reachability/paper.html) or [search the notation guide](https://siyuan-chat.github.io/market-crash-reachability/guide-flow.html) online. The reader offers a separate PDF download. Direct links such as [the path criterion](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:path) use the original LaTeX labels.

Run from the repository root with Node.js and a fresh Python 3.11 environment with assertions enabled. Keep this environment separate from the film tools. The site and the renderer pin different Markdown libraries.

~~~sh
python -m pip install numpy==2.4.6 scipy==1.17.1 markdown-it-py==3.0.0 mdit-py-plugins==0.4.2 latex2mathml==3.77.0 av==18.1.1
python -m pip install pymupdf==1.28.2 fonttools==4.67.0
python checks/release.py
python checks/links.py
python site/typesetting.py
python site/prepare_math.py
node --check site/reader.js
node --check site/symbols.js
node --check site/app.js
node --check site/experiments.js
node --check site/test_experiments.js
node site/test_experiments.js
python -B site/build.py
python -B site/test_experiments.py
python -B site/test_site.py
python -B site/preview_readme.py --check-pages
~~~

Open `build/pages/index.html` and `build/acceptance/README.html`. The preview renders Markdown and MathML locally, substitutes the archived 3:08 film for the matching GitHub attachment and links to the local films. GitHub supplies its own math renderer, player and live workflow badges. For a simple HTTP preview run `python -m http.server 8000 --directory build/pages --bind 127.0.0.1`. Use a server with byte ranges for testing media seeks.

## Building the online edition

The [page view](page_view.py) preserves the original 70 pages and the [10 pages of notation](https://siyuan-chat.github.io/market-crash-reachability/guide.html). The [typesetting step](typesetting.py) reads the released files at build time to recover the Latin Modern glyphs, line breaks and vector drawings. Browsers display selectable text and SVG with native HTML links. The PDF is available as a separate download.

Hover over a variable or tap it to read a definition and follow the link to its section of the guide. The [lookup](symbols.js) uses typeface, page, selected indices and [local definitions](symbols.json). The guide covers symbols with more than one use. Choose **Reflow** for a narrow screen, a larger body font or MathML, and **Pages** to restore the original layout.

[The reader compiler](article.py) converts the TeX body, appendices, bibliography, supplement and companion guide to static HTML. It checks the source digest and uses the numbers and bibliography compiled by LaTeX and BibTeX. The [math preparation script](prepare_math.py) fetches KaTeX 0.16.22 from npm once, verifies the package checksum and caches the renderer under the build directory. The build emits typeset HTML, accessible MathML, local fonts and the KaTeX license. Readers can follow links and read formulas without JavaScript.

For a new edition, run the [manuscript build](../paper/README.md) in a working copy, then run `python site/article_index.py` to refresh the cross-reference index. Run `python site/layout_links.py` to refresh the link positions and destinations before repeating the site build. Review the page ranges and meanings in the symbol lookup. If figures change, run `python site/export_figures.py` with PyMuPDF 1.28.2 and check the eight SVGs against the originals. The figure exporter uses the printed captions to locate the two main plots. Recheck their crop bounds after layout changes. Review the reference and content counts in the tests when the manuscript changes.

## What the build verifies

- [The builder](build.py) checks the PDF against the release manifest, TeX against the production record, and the original media against [their hashes](../video/verification.json). It checks the [3:20 overview](../video/overview180/verification.json), all eight chapter buttons, 54 caption cues and all 16 return links in the [reading pages](reading.py). Equations use native MathML.
- [The series validator](../video/series/verify_series.py) checks episode order, IDs, citations against the TeX, the timed scripts, both caption formats, file hashes, stream and container metadata. It reads finished MP4 files. See the [production guide](../video/series/README.md) for full decoding, independent frame comparisons and narration checks.
- [The experiments](experiments.py) evaluate the overlapping schedule with [flow_curves.py](../video/flow_curves.py) and the sequential schedule with [model.py](../video/model.py). The build compares endpoints and signed areas against the overview, checks positivity and the dollar ledgers, and embeds 541 samples for each of 24 prices. The two horizontal axes refer to normalized execution time and completed paired turnover. The simple returns shown here differ from the paper’s log losses.
- [The browser logic](experiments.js) uses the aggregate bound and the connected-component criterion. Only the paper preset displays a constructive region. The separate distance example uses all ten prefixes of the fixed sequential path, with lower bounds rounded down. [Python](test_experiments.py) and [JavaScript](test_experiments.js) tests check the numerical values, boundary cases and graph presets.
- [Site regressions](test_site.py) check the generated file set, relative links, query strings, fragments, source roles, shot times, share card and citation. Each episode uses the first eight digits of its file hashes to refresh cached video, poster and subtitle files. Extra files fail the build. The [workflow](../.github/workflows/pages.yml) uploads only `build/pages`. Film production sources, voice weights, previews, tests and rendering intermediates stay outside it.

## Playback and accessibility

[Overview at 01:42](https://siyuan-chat.github.io/market-crash-reachability/?t=102#film) · [Prologue](https://siyuan-chat.github.io/market-crash-reachability/?episode=00#series) · [Sources](https://siyuan-chat.github.io/market-crash-reachability/sources.html)

The [episode index](https://siyuan-chat.github.io/market-crash-reachability/#episodes) lists all nine films. The [EP03 experiment](https://siyuan-chat.github.io/market-crash-reachability/?schedule=sequential&cents=2&asset=B#trades) opens on asset B with sequential two-cent trades. The display distinguishes the percentage return from the log loss. The common-loss experiment reads typed percentages and elasticities as decimal fractions, including scientific notation. The 50% construction and 100% endpoint are compared directly. For a residual price a/b and 2 − p = r/s, the aggregate bound excludes a target exactly when Nˢ aʳ < bʳ. Integer products exceeding 1,024 bits are bounded by outward rounding. If the two intervals overlap without settling the inequality, the page reports insufficient precision. Approximate chart positions and displayed Q values use the same residual fraction. Inputs are limited to 160 characters and a decimal scale of at most 128 places in either direction. Tests cover equality at 99.84%, subtractions close to 100%, the halving endpoint and equivalent exponent notation.

Follow a chapter to the overview or an episode to the series. Links to both previous overviews seek to the matching content. At 140 and 160 seconds a `cut=200` parameter distinguishes new chapter links from old timestamps. A valid two-digit episode takes precedence over the overview time. The optional `at` parameter seeks within an episode. Incoming links cue the film silently. Use Play or the space bar on the player to listen. The overview retains its visible captions. Each short film has a native subtitle track and a **CC below video** option that keeps text clear of the plots. For viewport widths up to 620 pixels the caption box opens by default. Opening it hides the native overlay. Offline previews read the same WebVTT from the page. Without JavaScript the default results and overview remain available, with direct film, text, subtitle and paper links.

For optional end-to-end regression, install Google Chrome and run the following commands in the site environment. The [test](test_browser.py) uses an isolated headless Chrome session and an ephemeral loopback server with byte ranges, then shuts both down. It tests all four experiments, five widths, keyboard and simulated touch, media seeks, history, delayed and missing media and a script-free page. It checks clipboard payloads through a stub to preserve the host clipboard. It writes local screenshots and `browser.json` under `build/acceptance`.

~~~sh
python -m pip install playwright==1.56.0
python -B site/test_browser.py
~~~

To regenerate the [share card](share.png) run `python -B site/share.py` with Pillow 13.0.0 on Windows with Segoe UI and Consolas. The plotted data come from the overlapping 20-cent example for B. The artwork is drawn locally, with no third-party chart service.
