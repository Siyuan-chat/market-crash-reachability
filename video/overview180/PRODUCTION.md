# When Can Markets Crash Without News?

**Local review cut • 200 seconds • 1920 × 1080 • 24 fps**

Play `When-Can-Markets-Crash-Without-News.mp4` from this directory. English captions are visible in the picture. The matching [SRT](English.srt) and [WebVTT](English.vtt) files are for editing, search and accessibility. Enabling an additional subtitle track in a player duplicates the captions. The [transcript](Narration.md) and [mathematics](Derivations.md) follow this cut's eight chapter boundaries.

## What is included

- [The exponent diagram](../threshold.py) evaluates the integral in Theorem 4.1 directly. The supporting [state comparison](../contrast.py) belongs to EP07. Both are checked in the numerical record. The directory name preserves earlier project links. The current film runs 3:20.

- [scenes.py](scenes.py) draws the diagrams with the repository's Manim CE camera, Cairo and typeset math. The black background and the mint and amber paths match the paired forward and reverse plots.
- [numbers180.py](numbers180.py) reads the final manuscript checksum and evaluates the original model. The [model record](model-checks.json) separates simple percentage returns, log loss in basis points, two numerical radial trials, the 88-cycle construction and the bounds after all ten prefixes.
- [Equations.tex](Equations.tex) and [Equations.pdf](Equations.pdf) contain 48 individual pdfLaTeX expressions. [plates.py](plates.py) samples their masks. Formula placement and text bounds are checked during rendering.
- The project archive supplies all 298 required Blender layer images under `build/series/columns` at its root. They use the existing [Blender scene](../Ten-assets.blend) with identical RGBA pixels to the production inputs. [market3d.py](../market3d.py) defines the motion clock. The optional original [layer renderer](../series/columns.py) requires Blender 4.5.3 with bpy and generates all 609 layers, including the separate rolling example unused in this edit.
- [voice.flac](voice.flac) is a 24 kHz PCM master, generated locally using Kokoro ONNX. This English reading uses af_heart at 65% and af_sarah at 35%, with US phonemes, speed 1.0. No time stretching. [cues.txt](cues.txt) is the editable script. [timing.json](timing.json) stores frame and audio sample boundaries.
- [make.py](make.py) produces H.264 video with BT.709 signalling, AAC mono at 48 kHz, eight seekable chapters, a PNG cover and a looping GIF. [audit.py](audit.py) decodes the export and checks its contents against the source data, speech and captions.
- [verification.json](verification.json) is the export report. The file one level above it, in video/, records the original project's paper and scene hashes. The checks use only those reference hashes.

## Reproduce from the project ZIP

Extract the entire ZIP before running any command. Keep the root paper, video, checks and build directories together. Run these commands from the extracted root in PowerShell 7. The tested target is Windows with Python 3.11, Segoe UI and Segoe UI Semibold. Use the saved PDF and speech master to avoid needing TeX, Blender and the speech weights. The pinned film environment includes an FFmpeg binary via imageio-ffmpeg.

```powershell
py -3.11 -m venv .film
$film = (Resolve-Path .film/Scripts/python.exe).Path
& $film -m pip install -r video/requirements.txt
& $film -m pip install PyMuPDF==1.28.2
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:OPENBLAS_NUM_THREADS = '1'
Set-Location video/overview180
& $film -B plates.py --saved
& $film -B numbers180.py
& $film -B make.py --pilot
& $film -B make.py --workers 3
& $film -B audit.py
```

The pilot encodes and decodes three seconds with audio and the critical exponent graph. A normal build uses eight intermediate files in the local build/ directory. To redo a failed chapter, run make.py --only 4 for the fifth chapter, then make.py --join and make.py --assets. The join step checks the source hashes. After changing a shared source file, rebuild all chapters. Run audit.py on the result. If you work from the original repository, populate build/series/columns from the archive first, or use the original Blender layer renderer.

## Optional regeneration

- With pdfLaTeX, Latin Modern and AMS fonts on PATH, run plates.py without --saved to regenerate the vector PDF. Shell escape stays disabled.
- To regenerate sound, create a separate Python 3.11 environment with ../requirements-voice.txt. Put kokoro-v1.0.onnx and voices-v1.0.bin together in a local directory. Their expected hashes are in [narrate.py](../narrate.py). These third-party weights are unnecessary for the picture build and are excluded from the ZIP. Run voice.py --models PATH to use the supplied phoneme score. Add --score only after editing the English copy. Changes in phonemizer or inference engine can change durations. The scheduler rejects overflow.
- To render the Blender layers from the supplied scene, run video/series/columns.py with Blender's bpy 4.5.3 environment from the extracted root. Use a separate environment for Blender so its NumPy requirement is independent of Manim.
- The production renderer checks each frame for text overflow. The export audit checks frame timestamps, fresh reference renders, decoded equation masks, speech envelope and lag, LUFS, peak level, caption strings, chapter offsets and the preview. Encoded bytes may differ across font, FFmpeg, CPU and operating system versions.

No upload, deployment, README edit or replacement of the existing 188-second cut is part of this project.
