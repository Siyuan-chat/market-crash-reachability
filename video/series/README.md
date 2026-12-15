# The paper in nine short films

[Series directory](https://siyuan-chat.github.io/market-crash-reachability/#series) · [Film manifest](manifest.json) · [Prior work](../../docs/RELATED_WORK.md) · [Media report](verification.json) · [3:20 overview](../overview180/PRODUCTION.md)

The prologue and eight section films accompany the [final manuscript](../../paper/paper.pdf). Each has five scenes, an English voice track, a poster, selectable WebVTT captions, an editing SRT and a timed transcript. Each finished film runs **60 seconds at 24 fps** (1,440 frames). The nine films total 12,960 frames. The [3:20 overview](../overview180/PRODUCTION.md) is a separate production.

## Verify the supplied films

Run all commands from the repository root in **PowerShell 7 on Windows** with Python 3.11, assertions enabled and a checkout containing the actual MP4 files.

```powershell
$ErrorActionPreference = 'Stop'
$env:PYTHONUTF8 = '1'
python -m venv build/series-check
$check = 'build/series-check/Scripts/python.exe'
& $check -m pip install numpy==2.4.6 av==18.1.1 pillow==13.0.0
& $check -B checks/release.py
& $check -B video/series/verify_series.py
```

The default [verifier](verify_series.py) decodes all nine files from a clean checkout. It needs no rendering cache, speech weights, TeX installation or Blender. It writes nine decoded contact sheets under `build/series/`. For a faster inspection of metadata, hashes, captions, links between records and transcript content, run

```powershell
& $check -B video/series/verify_series.py --quick
```

Quick mode skips frame and audio decoding. Both modes check the ordered IDs, section labels, paper pages, source assignments and citation locations in the [manuscript source](../../paper/paper.tex). They also check six files per episode against the manifest, plus the manifest, reference list, overview and paper against the saved report. External URLs still need a separate live check.

## Storyboard and scientific inputs

[The manifest](manifest.json) holds the titles, paper locations, experiments, assets and shot headings. Each shot links to entries in [references.json](references.json), which distinguishes citations in the manuscript from further reading. Each episode’s [timing file](03/timing.json) supplies five start frames, cue boundaries and measured speech samples. Divide frame numbers by 24 for seconds. The transcript links below give the scene text, timing, sources and return links.

| Film | Section and sequence | Basis for the picture |
| --- | --- | --- |
| [00](00/transcript.md) | Prologue · Information, hedging, liquidity, round trips, fixed benchmarks | Conceptual illustrations of Romer, Gennotte and Leland, Obizhaeva and Wang, and Gatheral lead to the question in the [introduction](../../paper/paper.pdf#page=1). |
| [01](01/transcript.md) | §1 · Nine orders, reversed timing, three terminal returns, separate ten-asset result | [Overlapping order model](../flow_curves.py), 20¢ per transfer. The arrows retain their directions. See the [opening question](../../paper/paper.pdf#page=1). |
| [02](02/transcript.md) | §2 · Buy, pause, sell, compare shares and dollars, restore holdings | The exact price flow at p = K = 1 and the [share round-trip result in Corollary 2.4](../../paper/paper.pdf#page=5). |
| [03](03/transcript.md) | §3 · Sequential orders, B’s activity clock, signed area, reversal, log loss | [Sequential model](../model.py), 2¢ per transfer. For the order in [equation (3.7)](../../paper/paper.pdf#page=7), B’s leading loss is 4 log bp and the computed loss is about 3.77 log bp. |
| [04](04/transcript.md) | §4 · Aggregate bound, halving, nine targets and the threshold at p = 1 | [Theorem 4.1](../../paper/paper.pdf#page=11), [integral](../threshold.py) and [radial replays](../global_paths.py). The analytic and numerical parameters appear separately. |
| [05](05/transcript.md) | §5 · Double the amounts, scale area, test graphs, compare turnover exponents | [Capacity criterion](../../paper/paper.pdf#page=14) and [turnover exponents](../../paper/paper.pdf#page=15). The order-size illustration is conceptual. |
| [06](06/transcript.md) | §6 · Price gap, pause, timed triangle, common recovery, unequal rates | [Hybrid model](../../paper/paper.pdf#page=16). The two-rate example in [art.py](art.py) uses the exact leg update from [the manuscript checks](../../paper/verify_manuscript.py). |
| [07](07/transcript.md) | §7 · The exact two-cent distance and a pair of same-price states | The first example follows [Table S1](../../paper/paper.pdf#page=61). [The second](../contrast.py) is a new model illustration. With all prices equal to one the left market needs at most 18¢, while the right requires more than 22¢. |
| [08](08/transcript.md) | [§8](../../paper/paper.pdf#page=20) and [§4.2](../../paper/paper.pdf#page=12) · Hypothetical bands, five pairs, exclusion, open breadth, three questions | [Rolling-band evidence](../global_notes.md). The columns replay the interval-checked example with nine excursions per pair. [Bound (S4.2)](../../paper/paper.pdf#page=66) places the maximum between five and nine. |

## Rebuild the films

The checked-in PDF of the equations includes the threshold and comparison panels. Regenerate the plates before the previews. For the revised films, use `--episode 4`, `--episode 7` and `--episode 8`, then seal the series after checking its proofs.

Production replaces generated files in the episode directories. Work in a separate checkout when comparing with the supplied edition. Stop on any nonzero command exit. Use three isolated Python 3.11 environments for graphics, narration and Blender. The small verification environment above is optional for production.

```powershell
$env:PYTHONUTF8 = '1'
python -m venv build/series-film
python -m venv build/series-voice
python -m venv build/series-blender
$film = 'build/series-film/Scripts/python.exe'
$voice = 'build/series-voice/Scripts/python.exe'
$blender = 'build/series-blender/Scripts/python.exe'
& $film -m pip install -r video/requirements.txt pypdfium2==5.13.0
& $voice -m pip install -r video/requirements-voice.txt
& $blender -m pip install bpy==4.5.3 numpy==1.26.4
```

The [graphics requirements](../requirements.txt) include Manim, Cairo, PyAV and imageio-ffmpeg. Use Segoe UI and the bundled FFmpeg executable with libx264 and AAC support. The Blender environment uses NumPy 1.26.4 while the graphics environment uses 2.4.6. Keep them separate. Fonts, operating system, inference runtime and codec builds can affect pixels, timing and hashes.

### Local narration

Download the two public assets from the [Kokoro ONNX model release](https://github.com/thewh1teagle/kokoro-onnx/releases/tag/model-files-v1.0) into the voice environment. Review upstream terms before use or redistribution. The model files stay outside the series directory.

```powershell
$url = 'https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.0'
curl.exe -fL "$url/kokoro-v1.0.onnx" -o build/series-voice/kokoro-v1.0.onnx
curl.exe -fL "$url/voices-v1.0.bin" -o build/series-voice/voices-v1.0.bin
```

[voice.py](voice.py) checks the SHA-256 values defined in [narrate.py](../narrate.py) before synthesis. Use `--models` with a directory containing both files to override the default environment directory.

| File | SHA-256 |
| --- | --- |
| `kokoro-v1.0.onnx` | `7d5df8ecf7d4b1878015a32686053fd0eebe2bc377234608764cc0ef3636a6c5` |
| `voices-v1.0.bin` | `bca610b8308e8d99f32e6fe4197e7ec01679264efed0cac9140fe9c29f1fbf7d` |

The British English style blends 72% `bm_george` with 28% `bm_lewis`. The [script](script.json) and [phoneme score](phonemes.json) drive local synthesis at normal speed. The voice stage measures each phrase, distributes reading pauses and writes the per-film 24 kHz lossless master in `build/series/`, plus timing, SRT and WebVTT files in the episode directory. If the script changes, update number readings and pronunciations in `voice.py`, run `& $voice -B video/series/voice.py --score` and review the regenerated score before synthesis.

### Formula plates and the first film to rebuild

[plates.py](plates.py) combines selected expressions from the [overview TeX](../Equations.tex) with the series equations. The command below uses the supplied [vector PDF](Equations.pdf). To change formulas, run the same command without `--use-saved` with pdfLaTeX, amsmath, amssymb and Latin Modern installed. This regenerates the series PDF. The compiler samples formula masks locally for Cairo.

EP03 needs no Blender columns. Use it to inspect the signed-area animation and speech timing before a full render.

```powershell
& $film -B video/series/plates.py --use-saved
& $voice -B video/series/voice.py --episode 03
& $film -B video/series/render_series.py --episode 03 --proof
& $film -B video/series/render_series.py --episode 03
```

Inspect `build/series/03-proof.jpg` for three samples from each scene. The final command writes [film.mp4](03/film.mp4) and [poster.jpg](03/poster.jpg). Proof mode alone produces a still sheet. A changed local encode may differ from the recorded release hashes.

### Ten-asset columns

EP01, EP04 and EP08 use isolated 3D layers from [Ten-assets.blend](../Ten-assets.blend). For a clean checkout, render the 609 frames with the separate Blender interpreter.

```powershell
& $blender -B video/series/columns.py
```

This edition reused the existing 609 source layers with the alternative command below. It requires a full [overview render](../README.md) in `video/build/short/3d/`, including `render.json` and `reopened.json`. [columns.py](columns.py) checks the scene digest, render status, input hashes and reopened-scene report, then verifies and copies the 1440 × 640 RGBA layers into `build/series/columns/`.

```powershell
& $film -B video/series/columns.py --reuse
```

Frames 1–191 cover halving, 192–298 the nine-target family and 299–609 the rolling-band example. Column height is linear in the price ratio. The renderer uses the underlying graphics layers independently of the overview MP4.

### All nine episodes

With the weights, formula plates and columns ready, run

```powershell
& $voice -B video/series/voice.py --all
& $film -B video/series/render_series.py --all --workers 3
```

[render_series.py](render_series.py) checks each local master hash, draws the five scenes and encodes 1920 × 1080 H.264, constant 24 fps, yuv420p and mono English AAC at 48 kHz. [colour.py](colour.py) sets BT.709 metadata and puts the MP4 index before the media data. Reduce `--workers` for machines with limited memory. To resume a failed episode, repeat its `--episode` commands. Local masters, speech caches, sheets, temporary encodes and masks stay in the ignored `build/series/` tree.

## Production checks and release records

For a reproduction against the existing release, use the graphics environment with all nine local voice masters, formula masks and column layers available.

```powershell
& $film -B video/series/verify_series.py --compare
```

This performs the full decode and checks nine decoded samples per episode against newly drawn frames. It also checks master hashes and compares each speech cue with its local lossless source. Existing release hashes must still match.

**Only for a new production**, after reviewing every film, run the following pair. The first command performs the deep comparisons and rewrites the transcripts, manifest hashes, durations and verification report for all nine episodes. Inspect changes in the working tree if interrupted. The second verifies the newly recorded release independently of rendering caches.

```powershell
& $film -B video/series/verify_series.py --seal
& $film -B video/series/verify_series.py
```

The verifier checks frame timestamps, decoded sample peaks, cue energy, SRT and WebVTT agreement, reading speeds and caption boundaries. It checks the reference links against the paper’s citation keys and line numbers. Review speech, final consonants, transitions, caption placement and the most crowded frame of each film by eye and ear. Sampled image comparisons cannot certify every frame’s composition. Media checks complement the [scientific reproduction steps](../../REPRODUCE.md). See the [rights notice](../../NOTICE.md) and [site guide](../../site/README.md) for scope and packaging.
