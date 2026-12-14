# When Can Markets Crash Without News?

[Play by chapter](https://siyuan-chat.github.io/market-crash-reachability/#film) · [Download the film · 3:08](When-Can-Markets-Crash-Without-News.mp4?raw=1) · [English captions](English.srt) · [Narration script](Narration.md) · [Voice master](voice.flac) · [Blender scene](Ten-assets.blend) · [Poster](Cover.png) · [Preview](Preview.gif) · [Checks](verification.json)

A paired trade moves two prices. Which combination of price changes cancels its direct effect? The film derives a bound for all N assets, then uses the same quantity to construct large losses. It also shows how paired price cycles can produce two consecutive lower closes.

[Derivations and timestamps](Derivations.md) · [LaTeX source](Equations.tex) · [Typeset equations](Equations.pdf) · [Original three-asset checks](model_notes.md) · [Ten-asset trial and interval evidence](global_notes.md)

The film runs 3 minutes 8 seconds, including English narration and captions. It uses a black field, Segoe UI text and pdfLaTeX equations set with Latin Modern Sans and mathematical symbols. Graphic labels round only after numerical evaluation. The curves illustrate possible paths in the model. No crash probability is estimated.

## Scientific source and reading guide

The only scientific input is the [frozen English manuscript](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex) in [checkout 856da42](https://github.com/Siyuan-chat/market-crash-reachability/tree/856da4279f7d5137680f25892c4497ea78fdffbb). The [scientific manifest](../release/SHA256SUMS_V22_R7_FINAL) pins the complete TeX.

| Time | Argument | Evidence |
| --- | --- | --- |
| 00:05 | Closing a dollar ledger leaves a price gap. | Exact normalized update with 20¢ transfers. |
| 00:15 | Trade order, signed area and price. | [New numerical replay](flow_curves.py) with overlapping orders in the simultaneous class. The filled curves are net purchases, the blue curves are computed prices. The last panel uses 2¢ with a rescaled vertical axis. |
| 00:28 | The maximum minimum area is at most 1/N². | Closure and the slope restriction imply the triangular envelope. The dashed segments are upper bounds. The curves for critical turnover compare asymptotic powers. |
| 00:50 | The aggregate cannot cross one from above. | [Power-law proof](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1123-L1133) for p below two. |
| 01:10 | Full coverage limits the common log loss. | [Analytical ceiling and intersection](bounds.py). The bound is necessary. Equality remains open for the stated ten-asset case. |
| 01:25 | Rotate the high component and equalize the integrated recovery weights. | [Analytical construction](../submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex#L1949-L1967) and [separate numerical replay](global_paths.py) with different parameters. |
| 01:54 | Nine target prices can approach zero. | The unbounded-loss proof holds for the analytical family. The displayed replay uses a positive terminal direction of 0.01. |
| 02:04 | A price cycle accumulates a positive dollar balance. | [Analytical pair schedule](paired_cycles.py) with a floating-point replay. The cycle amplitude solves the closure equation. |
| 02:29 | At least half rounded down, at most N−1 double lower closes. | Proof under the stated complete-graph parameters. At 02:48 the film switches to the separate interval-checked schedule. |
| 02:53 | The distance is exactly 2¢ after eight trades. | [Original sequential path](model.py) with two log basis points required per asset. |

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

[story.txt](story.txt) gives the seconds per line. [script.py](script.py) produces the [timing](timing.json), SRT and narration manuscript. [canvas.py](canvas.py) uses the Manim camera, partial vector paths, MoveAlongPath and Cairo labels. [film.py](film.py) draws the explanatory layers. [render.py](render.py) exports H.264, 1920 × 1080, 24 fps, CRF 15, BT.709, yuv420p with eleven chapters and a front-loaded index. [preview.py](preview.py) condenses the overlapping-order comparison into a 9.6-second loop. Fonts, operating systems and render builds may affect pixels and file hashes.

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

[verify.py](verify.py) checks all video timestamps, speech in each caption window, waveform alignment to the voice master, true peaks, loudness, background luma, typography, the caption manuscript and each asset. It compares 33 decoded frames with fresh model renders, tests three transfer sizes against the paper’s [independent integrator](../submission/v22-triple-crash-criteria/check_v22.py), and reruns the repository regression and integrity checks. See the [results and hashes](verification.json).

The paper’s [first interval program](support/certify_five_targets.py) is a byte-identical copy of the [historical source cited on line 2367](https://github.com/Siyuan-chat/market-crash-reachability/blob/c6776fc05221fdb3e591ecf4dff841d0bc303966/verification/activity_driven/certify_five_targets.py). [witness.py](witness.py) verifies its digest and runs a copy under build. The [rational-grid checker](../research/v19-activity-recovery/verify_c1_independent_rational.py) runs with its output held in memory. These two checks cover the specified rolling construction. Their agreement is internal evidence. The general mathematical claims rely on the proofs in the manuscript.

[Project status](STATUS.md) · [License scope](../NOTICE.md)
