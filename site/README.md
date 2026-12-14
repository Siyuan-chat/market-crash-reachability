# Research homepage

[Open the site](https://siyuan-chat.github.io/market-crash-reachability/) · [Film](../video/README.md) · [Paper](../submission/v22-triple-crash-criteria/V22_R7_Final.pdf)

Run from the repository root with Python 3.11. The [build](build.py) uses NumPy and SciPy and requires assertions.

~~~sh
python -m pip install numpy==2.4.6 scipy==1.17.1
python site/build.py
python -m http.server 8000 --directory build/site --bind 127.0.0.1
~~~

Open the printed local address. Select an asset and an order size. Hover over a path for the forward and reverse changes at the same fraction of execution time. The displayed endpoint changes are simple returns in percent or basis points. The small-turnover expansion in the paper uses log loss. Both schedules start at one and finish with closed dollar ledgers.

The build evaluates [the same overlapping orders as the film](../video/flow_curves.py), checks endpoints and signed areas against [the production report](../video/verification.json), then embeds 541 samples per curve. It verifies the MP4, poster, paper and captions before copying them. The film has visible captions and an optional text track. A chapter link such as [the aggregate bound](https://siyuan-chat.github.io/market-crash-reachability/?t=50#film) cues the player. Press play to listen.

The [Pages workflow](../.github/workflows/pages.yml) publishes only the eight generated or copied files in build/site. The [paper build](../.github/workflows/v22-r7-final-pdf.yml) uses a fixed scientific commit and is separate from site deployment. If a new PDF is pushed by the Actions bot, run the Pages workflow manually to refresh its copy.
