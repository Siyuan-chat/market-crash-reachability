# When Can Markets Crash Without News?

## Research homepage · 3:00

[Watch the overview](https://siyuan-chat.github.io/market-crash-reachability/#film) · [MP4](overview180/When-Can-Markets-Crash-Without-News.mp4) · [Transcript](https://siyuan-chat.github.io/market-crash-reachability/transcript.html) · [Derivations](https://siyuan-chat.github.io/market-crash-reachability/derivations.html)

Can ten prices fall by half? Why is a simultaneous 70% fall impossible in the same model? Seven chapters connect the trading clock and signed area to the aggregate bound, the construction, rolling limits and the remaining distance to a loss target.

The [production files](overview180/PRODUCTION.md) and [verification record](overview180/verification.json) preserve the reviewed cut. The MP4 has 4,320 frames at 24 fps and 49 English cues. For a fresh checkout, generate the Blender layers with [columns.py](series/columns.py) before rendering. The local production archive also includes the rendered layers.

The repository README keeps the 3:08 film below. Its six chapter links lead to the corresponding explanations in the new player.

## Archived overview · 3:08

The [188-second narrated film](When-Can-Markets-Crash-Without-News.mp4) has a different opening. The opening explains the trading clock, how the sign of the area changes and why dollar closure differs from a share round trip. The aggregate bound and the constructions precede the turnover laws. The closing sequence returns to sequential execution and asks three questions about reachability.

This edit supersedes the earlier cut at [f55ae8c](https://github.com/Siyuan-chat/market-crash-reachability/tree/f55ae8cc05ff1b6a08945fd90cdae1fccb8f572d/video). Both run 3:08. The [archived transcript](Narration.md) and [derivations](Derivations.md) cover the original 13 scenes.

### Archived verification on 15 December 2026 JST

- [Production report](verification.json) for the [MP4](https://github.com/user-attachments/assets/a6363537-bde4-400d-98b8-fbb816449eb2) with SHA-256 `6f02914baf86f9b491204ab4890f9da65d1eee49517fd4f1eeaca05dca613b8f`. At the time of this release the site, local export and GitHub README used the same edit.
- Decoded 4,512 frames at 1920 × 1080 and 24 fps. Compared 39 frames with fresh renders. Matched 44 captions to the narration and checked speech timing, loudness and peaks. The [preview](Preview.gif) contains 94 frames over 9.6 seconds.
- Checked all 119 [typeset elements](Equations.pdf) across 25 decoded frames. Minimum luminance correlation to the reference was 0.999202. The report maps each element to its PDF page and video coordinates.
- Reopened the [Blender scene](Ten-assets.blend) and checked all 6,090 column heights. Recomputed share counts, the 70% exclusion and the two execution schedules. The [derivations](Derivations.md) separate proofs, interval certificates and numerical replays.
- Both interval programs, the manuscript regressions, construction checks and all 24 frozen file hashes passed. The [site build](../site/README.md) checks the film and captions, twelve price paths, links and chapter times before deployment.

[Production instructions](README.md) · [Paper](../paper/paper.pdf) · [Deployment history](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml)
