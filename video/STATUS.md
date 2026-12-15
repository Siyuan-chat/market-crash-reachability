# When Can Markets Crash Without News?

## Website overview · 3:20

[Chapter player](https://siyuan-chat.github.io/market-crash-reachability/#film) · [MP4](overview180/When-Can-Markets-Crash-Without-News.mp4) · [Transcript](overview180/Narration.md) · [Derivations](overview180/Derivations.md)

Can ten prices fall by half? Why is a simultaneous 70% fall impossible in the same model? Eight chapters connect the trading clock and signed area to the aggregate bound, the construction, rolling limits and the remaining distance to a loss target.

The [production files](overview180/PRODUCTION.md) and [verification record](overview180/verification.json) preserve the reviewed cut. The MP4 has 4,800 frames at 24 fps and 54 English cues. For a fresh checkout, generate the Blender layers with [columns.py](series/columns.py) before rendering.

The [nine one-minute films](series/README.md) accompany the [final manuscript](../paper/paper.pdf). The player accepts the chapter times from both earlier editions.

The new section at 02:20 and EP04 use [the same integral](threshold.py). EP07 adds [two states at the same price](contrast.py), with separated bounds on further turnover. EP08 cites Theorem S2.1 and Eq. (S4.2).

## Earlier companion film · 3:08

The [188-second narrated film](When-Can-Markets-Crash-Without-News.mp4) opens with the trading clock, the sign of the area and the distinction between dollar closure and a share round trip. The aggregate bound and the constructions precede the turnover laws. The closing sequence returns to sequential execution and asks three questions about reachability.

The [transcript](Narration.md) and [derivations](Derivations.md) cover all 13 scenes. For the model and numerical data, see the [three-asset calculations](model_notes.md) and [ten-asset paths](global_notes.md).

### Media checks for the 3:08 film

- [Production report](verification.json) for the [MP4](https://github.com/user-attachments/assets/a6363537-bde4-400d-98b8-fbb816449eb2) with SHA-256 `6f02914baf86f9b491204ab4890f9da65d1eee49517fd4f1eeaca05dca613b8f`.
- Decoded 4,512 frames at 1920 × 1080 and 24 fps. Compared 39 frames with fresh renders. Matched 44 captions to the narration and checked speech timing, loudness and peaks. The [preview](Preview.gif) contains 94 frames over 9.6 seconds.
- Checked all 119 [typeset elements](Equations.pdf) across 25 decoded frames. Minimum luminance correlation to the reference was 0.999202. The report maps each element to its PDF page and video coordinates.
- Reopened the [Blender scene](Ten-assets.blend) and checked all 6,090 column heights. Recomputed share counts, the 70% exclusion and the two execution schedules. The [derivations](Derivations.md) separate proofs, interval certificates and numerical replays.
- To check the paper and both interval implementations, follow the [reproduction guide](../REPRODUCE.md). The [site build](../site/README.md) checks the website player and captions, price paths, links and chapter times before deployment.

[Production instructions](README.md) · [Paper](../paper/paper.pdf) · [Notation guide](../paper/guide.pdf) · [Website workflow](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml)
