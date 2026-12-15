# When Can Markets Crash Without News?

[Watch the overview · 3:20](https://siyuan-chat.github.io/market-crash-reachability/#film) · [Eight chapters and production files](overview180/PRODUCTION.md) · [Nine short films](series/README.md)

## Earlier companion film · 3:08

[Download the film](When-Can-Markets-Crash-Without-News.mp4?raw=1) · [English captions](English.srt) · [Narration script](Narration.md) · [Voice master](voice.flac) · [Blender scene](Ten-assets.blend) · [Poster](Cover.png) · [Preview](Preview.gif) · [Checks](verification.json)

A paired trade moves two prices. Which combination of price changes cancels its direct effect? The film derives a bound for all N assets, then uses the same quantity to construct large losses. It also shows how paired price cycles can produce two consecutive lower closes.

[Derivations and timestamps](Derivations.md) · [LaTeX source](Equations.tex) · [Typeset equations](Equations.pdf) · [Three-asset checks](model_notes.md) · [Ten-asset trial and interval evidence](global_notes.md)

The film runs 3 minutes 8 seconds, including English narration and captions. It uses a black field, Segoe UI text and pdfLaTeX equations set with Latin Modern Sans and mathematical symbols. Graphic labels round only after numerical evaluation. The curves show how trade order, the execution schedule and the price limits determine which losses a path can reach.

## Scientific source and reading guide

The [final manuscript](../paper/paper.pdf) gives the model and proofs. The [supplement](../paper/supplement.tex) covers the numerical trials and interval calculations. See the [notation guide](../paper/guide.pdf), [source files](../paper/README.md) and [checksums](../SHA256SUMS).

| Time | Argument | Evidence |
| --- | --- | --- |
| 00:00 | Can every price fall under fixed fundamentals? | Each sale funds an equal purchase. Every asset must finish with a closed dollar ledger. |
| 00:05 | Trading activity drives recovery. | The price stays fixed during a pause. Buying and selling B for 20¢ each produces a 3.3% decline from the exact price equation. |
| 00:21 | Reversing the order reverses the signed area. | [Overlapping-order replay](flow_curves.py) for A, B and C. At 2¢ per trade the forward loss for B is 2.4 log basis points. |
| 00:41 | Equal dollars can correspond to unequal share counts. | [Corollary 2.4 on share round trips](../paper/paper.pdf#page=5) from the benchmark. |
| 00:48 | The aggregate cannot cross one from above. | [Theorem B.4](../paper/paper.pdf#page=23) for p below two. |
| 01:04 | The common log loss is bounded. | [Analytical ceiling](bounds.py). Ten prices at 30% of their initial levels give a sum of squares below one. |
| 01:19 | Halve all ten prices by rotating the high component and equalizing cumulative recovery. | [Theorem F.3](../paper/paper.pdf#page=37) and [numerical replay](global_paths.py) with different parameters. |
| 01:44 | Nine prices can approach zero. | The family in [Theorem F.4](../paper/paper.pdf#page=38) sends the terminal direction of each target toward zero. The replay uses 0.01. |
| 01:53 | Price cycles fund two final sales. | [Paired construction](paired_cycles.py) with a floating-point replay. The amplitude solves the closure equation in [Appendix F.3](../paper/paper.pdf#page=41). |
| 02:09 | Five of ten assets can close at both lower limits. All ten cannot. | [Corollary 4.4](../paper/paper.pdf#page=12) bounds the count. [Theorem S2.1](../paper/paper.pdf#page=62) gives a [separate interval certificate](global_notes.md) for five targets and a geometric index decline above 16%. |
| 02:23 | Turnover scales with the square root of a small target when area capacity is positive and session constraints stay slack. | See [Theorem 5.5](../paper/paper.pdf#page=14) and [Corollary 5.6 for two assets](../paper/paper.pdf#page=15). |
| 02:40 | Exactly 2¢ remain after eight transfers. | [Sequential orders](model.py) with a target of two log basis points per asset in [Table S1](../paper/paper.pdf#page=61). B loses 3.8 log basis points at completion. |
| 02:58 | Three questions about reachability. | Which losses are possible, how much trading do they require and how much remains? |

[Read the 3:08 transcript](Narration.md) · [Follow the derivations](Derivations.md) · [Website overview and transcript](https://siyuan-chat.github.io/market-crash-reachability/transcript.html)

## Reproduce the edit

Run from the video directory in this checkout using Python 3.11 on Windows. The main build uses two separate environments because Blender 4.5.3 and Manim 0.20.1 need different NumPy versions. Use a Python 3.11 executable for both environment creation commands. The full equation build also needs pdfLaTeX on PATH, with amsmath, amssymb and lmodern available. To use the supplied PDF without installing TeX, add --use-saved to the compile_math.py command.

~~~powershell
python -m venv .venv
python -m venv build/blender-env
$film = '.venv/Scripts/python.exe'
$blender = 'build/blender-env/Scripts/python.exe'
& $film -m pip install -r requirements.txt pypdfium2==5.13.0
& $blender -m pip install bpy==4.5.3 numpy==1.26.4
& $film -B witness.py
& $film -B script.py
& $film -B flow_curves.py
& $film -B paired_cycles.py
& $film -B bounds.py
& $film -B math_source.py
& $film -B compile_math.py
& $blender -B market3d.py --test
& $blender -B market3d.py
& $blender -B check_blend.py
& $film -B render.py --sample --scenes 1
& $film -B render.py --all --workers 3
& $film -B preview.py
& $film -B verify.py
~~~

[story.txt](story.txt) gives the seconds per line. [script.py](script.py) produces the [timing](timing.json), SRT and narration manuscript. [canvas.py](canvas.py) uses the Manim camera, partial vector paths, MoveAlongPath and Cairo labels. [film.py](film.py) draws the explanatory layers. [render.py](render.py) exports H.264, 1920 × 1080, 24 fps, CRF 15, BT.709, yuv420p with thirteen chapters and a front-loaded index. [preview.py](preview.py) condenses the overlapping-order comparison into a 9.6-second loop. Fonts, operating systems and render builds may affect pixels and file hashes.

[market3d.py](market3d.py) constructs the editable Blender meshes, fixed orthographic camera and keyframes. The 609-frame source includes halving on frames 1–191, nine targets on 192–298 and rolling bands on 299–609. Column height measures the price ratio linearly. The camera stays fixed. The two global simulations slow down rapid model changes for readability. The interval witness follows the two session clocks. The analytical pair replay is generated by Python from all 179 legs and expands the final two sales for visibility. The final film retimes the clips and adds labels. The Blender file contains the ten-asset sequences. The entire edit is in Python.

[check_blend.py](check_blend.py) reopens the saved scene with embedded script execution disabled and independently compares all 6,090 keyframed heights with the model. To resume an interrupted render with unchanged code and inputs, run market3d.py with the --resume option. Re-render any changed chapters using render.py --scenes followed by their zero-based indices. Run render.py --join and verify.py after all affected clips are complete. The optional [job runner](job.py) records process identities and local logs under the ignored build directory.

### Formula rendering

[math_source.py](math_source.py) fills numerical labels from the same model calculations used by the animation. It writes the [TeX source](Equations.tex) with a named expression for each page. The [compiler](compile_math.py) runs pdfLaTeX with shell escape disabled, rejects missing glyphs and checks that no ink touches a page boundary. The [PDF](Equations.pdf) contains one vector formula or mathematical label per page. The production build used pdfTeX from TeX Live 2026, pypdfium2 5.13.0 and Pillow 13.0.0.

The renderer samples each PDF page at 12 pixels per PDF point. The [Cairo layer](latex_layer.py) downsamples each mask to the actual scene size, preserves the aspect ratio and applies the existing color and opacity. Only one set of equations is visible where two panels crossfade. The frame renderer checks formula bounds and intersections. Titles, prose, subtitles and moving numerical counters retain the original display typography.

To change an equation, edit math_source.py, rebuild Equations.tex and the PDF, and rerender the film and GIF. Verification checks the source against the model and compares the luminance of every formula region with decoded MP4 frames. Each entry in the verification report maps a formula to a PDF page, a video frame and its pixel coordinates. Generated masks and compile logs are local under build/latex.

### English narration

The film uses Kokoro in British English. The style vector combines 72% bm_george and 28% bm_lewis. Text and speech synthesis stay on the local machine. The [caption source](story.txt), [pronunciation score](pronunciation.json), [cue measurements](speech.json) and [lossless narration](voice.flac) are included. The English subtitles are burned in. The SRT is an alternative for editing and accessibility.

The included 24 kHz mono FLAC can be used directly in the film build. To recreate the voice, run these optional commands after script.py in the video directory. The two public model files are separate downloads. [narrate.py](narrate.py) checks both SHA-256 digests before inference.

~~~powershell
python -m venv build/voice-env
$voice = 'build/voice-env/Scripts/python.exe'
& $voice -m pip install -r requirements-voice.txt
$url = 'https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.0'
curl.exe -fL "$url/kokoro-v1.0.onnx" -o build/voice-env/kokoro-v1.0.onnx
curl.exe -fL "$url/voices-v1.0.bin" -o build/voice-env/voices-v1.0.bin
& $voice -B narrate.py --sample
& $voice -B narrate.py
~~~

For a change to the text, edit story.txt and rerun script.py. Run [pronounce.py](pronounce.py) with the voice interpreter to regenerate the score before synthesizing. This step uses eSpeak NG only for phonetic transcription. The score spells out percentages, decimal places and tickers. Check new pronunciations before rendering. The original score can be reused unchanged for this release.

Synthesis preserves the cue windows by adjusting the speech rate before generation. Phrases include a short lead and tail. The master has 4,512,000 samples. The final mix uses a 55 Hz high-pass filter, a target of −18 LUFS and a −2 dBTP limiter before encoding mono AAC at 48 kHz and 144 kb/s. The [timing report](speech.json) records the start and end samples, rate and gain for each phrase. The final checks measure loudness again after decoding.

## Evidence

[verify.py](verify.py) checks all video timestamps, speech in each caption window, waveform alignment to the voice master, true peaks, loudness, background luma, typography, the caption manuscript and each asset. It compares 39 decoded frames with fresh model renders, tests three transfer sizes against the paper’s [independent integrator](../paper/verify_manuscript.py), and reruns the manuscript, [construction](../paper/verify_global_constructions.py) and [release](../checks/release.py) checks. See the [results and hashes](verification.json).

[Supplement S2.2](../paper/paper.pdf#page=63) describes two checks of the five-target schedule. The [interval program](../paper/certify_five_targets.py) evaluates the price primitives directly. The [rational-grid checker](../paper/verify_rolling.py) brackets their inverses on a separate grid. To generate animation labels, [witness.py](witness.py) checks the digest of the [film copy](support/certify_five_targets.py) and runs it under `build/`. These calculations apply to the specified schedule. The general bounds follow from the proofs in the manuscript.

[Project status](STATUS.md) · [License scope](../NOTICE.md)
