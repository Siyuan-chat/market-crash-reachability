# When Can Markets Crash Without News?

## Current release

Completed and verified locally on 15 December 2026 JST. The active film is [the narrated 188-second MP4](When-Can-Markets-Crash-Without-News.mp4). This edit typesets the mathematics throughout the eleven chapters using pdfLaTeX. The black background, sans-serif text, scientific inputs, proof sequence, captions, voice and animation timing are preserved. The English SRT and the encoded AAC packets match the previous cut byte for byte.

## Evidence and reproduction

- [Equations.tex](Equations.tex) and [Equations.pdf](Equations.pdf) contain the 113 mathematical elements. Their page numbers, decoded frame positions and comparisons appear in [verification.json](verification.json) under `picture.math_typesetting`.
- All 4,512 frames decoded at 1920 × 1080 and 24 fps. Across the 21 sampled frames that cover the entire typeset set, the lowest measured luminance correlation to the rendered reference was 0.999305. The [preview](Preview.gif) runs for 9.6 seconds.
- The first transition test in production exposed overlapping equations. The old expression now clears before the next appears. All 192 samples across 12 transitions passed before the final render.
- The model, independent interval checks, manuscript regressions, scientific manifest and documentation checks passed. [Derivations](Derivations.md) distinguish proofs, certificates and floating-point replays.
- [Production instructions](README.md) cover a clean rebuild, including regeneration from the retained equation source.

[Watch on the project site](https://siyuan-chat.github.io/market-crash-reachability/#film) · [Read the final paper](../submission/v22-triple-crash-criteria/V22_R7_Final.pdf) · [Site build and checks](../site/README.md). The website and film share the same MP4. The repository README uses a separate GitHub attachment with identical bytes.
