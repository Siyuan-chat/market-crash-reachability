# When Can Markets Crash Without News?

**Siyuan Ye** · Independent Researcher · 14 December 2026 · **Frozen preprint**

[**Read the paper · PDF, 71 pages**](paper/paper.pdf) · [**Interactive project page**](https://siyuan-chat.github.io/market-crash-reachability/) · [Complete LaTeX](paper/paper.tex) · [Reproduce](REPRODUCE.md) · [Lean checks](formal/README.md) · [Cite](#citation) · [**Earlier editions**](docs/VERSIONS.md)

Can every price fall when fundamentals stay fixed and each asset has as many dollars bought as sold? **Yes.** Each sale funds an equal purchase. Trading activity lets earlier price changes fade. When trading stops, prices stand still. Reversing the same nine transfers turns three losses into three gains while every dollar balance still ends at zero.

The paper treats a crash as a **reachability problem**. Given the price dynamics and trading rules, which losses are possible? How much turnover do they require? From the current state, how much more trading would it take?

## Watch the film

**3:08 · 1080p · English narration and captions** &nbsp; [Open the chapter player](https://siyuan-chat.github.io/market-crash-reachability/#film) · [Download MP4](video/When-Can-Markets-Crash-Without-News.mp4?raw=1)

https://github.com/user-attachments/assets/a6363537-bde4-400d-98b8-fbb816449eb2

[00:21 · Signed area](https://siyuan-chat.github.io/market-crash-reachability/?t=21#film) · [00:48 · N-asset bound](https://siyuan-chat.github.io/market-crash-reachability/?t=48#film) · [01:19 · Ten assets](https://siyuan-chat.github.io/market-crash-reachability/?t=79#film) · [01:53 · Rolling limits](https://siyuan-chat.github.io/market-crash-reachability/?t=113#film) · [02:23 · Turnover](https://siyuan-chat.github.io/market-crash-reachability/?t=143#film) · [02:40 · Distance](https://siyuan-chat.github.io/market-crash-reachability/?t=160#film)

[Read the transcript](https://siyuan-chat.github.io/market-crash-reachability/transcript.html) · [Follow the derivations](https://siyuan-chat.github.io/market-crash-reachability/derivations.html) · [English subtitles](video/English.srt)

<details>
<summary>Film cover, animated preview and production files</summary>

| [Watch the film](https://siyuan-chat.github.io/market-crash-reachability/#film) | Signed area and price paths |
|---|---|
| [![Film cover with computed asset paths](video/Cover.png)](https://siyuan-chat.github.io/market-crash-reachability/#film) | ![Reversing trade order reverses the signed area and changes terminal prices](video/Preview.gif) |

[Script](video/Narration.md) · [Subtitles](video/English.srt) · [Derivations](video/Derivations.md) · [Equations](video/Equations.pdf) · [Animation source and checks](video/README.md)

</details>

## From trade order to market-wide loss

For asset $i$, let $X_i$ be purchases minus sales in dollars and $A_i$ be purchases plus sales. When every ledger closes, $X_i(T)=0$. At small paired turnover $M$, the leading term in terminal log loss is the **signed area** traced by the ledger against gross activity.

$$
L_i(T)=\frac{\kappa}{D_F}\int_0^T X_i\,dA_i+O(M^3).
$$

Here $\kappa$ sets recovery strength and $D_F$ is the benchmark depth scale. Reversing the order flips the sign of the area. The direct effects of purchases and sales cancel to first order, while the amount of recovery depends on when each trade occurs.

For the power law with $p<2$, write $x_i=S_i/F$. Paired transfers cancel in the aggregate $Q=\sum_i x_i^{2-p}$. Recovery prevents $Q$ from crossing below one. If all $N$ assets lose at least $\delta$ in log terms, then

$$
1\le Q(T)\le N e^{-(2-p)\delta}
\quad\Longrightarrow\quad
\delta\le\frac{\log N}{2-p}.
$$

**All ten prices can halve, yet they cannot all drop by 70%.** In the paper's ten-asset case with $p=0$, a 70% decline across all ten would imply $Q\le 10(0.30)^2=0.9$, below the floor. A separate construction lets nine prices approach zero while the tenth carries the remaining weight.

| Question | Result and evidence |
|---|---|
| Does balancing dollars restore the original shares? | Equal dollar amounts buy and sell different quantities when prices differ. The [dissipation identity](paper/paper.tex#L481-L518) rules out profitable share round trips from the benchmark. |
| How many prices can close at the lower limit twice? | Five of ten assets can do so under rolling ±25% bands. The [bounds](paper/paper.tex#L717-L735) put the maximum between five and nine. A [separate interval-verified path](video/global_notes.md) achieves five and lowers the geometric price index by over 16%. |
| How much trading does a small loss require? | Quadrupling the target roughly doubles the turnover when area capacity is positive and session constraints stay slack. The [two-asset laws](paper/paper.tex#L839-L848) at half coverage have exponents of one third or one quarter. |
| How far is the current state from crisis? | After eight sequential transfers in the [worked example](paper/paper.tex#L914-L1021), exactly 2¢ of additional turnover closes all three ledgers and puts every loss above two log basis points. |

[Results and evidence](docs/RESULTS_AND_EVIDENCE.md) · [Project status](docs/STATUS.md)

## Frozen preprint and verification

The [14 December 2026 snapshot](https://github.com/Siyuan-chat/market-crash-reachability/tree/frozen-2026-12-14) fixes the PDF, typesetting inputs, computational checks and proof sources. Verify the [checksums](SHA256SUMS) and run the manuscript tests with Python 3.11.

~~~sh
python checks/freeze.py
python checks/manuscript.py
~~~

The [Lean project](formal/README.md) checks selected results on signed area and graph structure, aggregate loss, execution costs and minimum remaining turnover. Its 58 theorems include supporting lemmas. The full manuscript has further analytic proofs. See the [assumptions and scope](formal/README.md), [axiom report](formal/axioms.txt) and [reproduction instructions](REPRODUCE.md).

## Citation

Siyuan Ye (2026). *When Can Markets Crash Without News?* Frozen preprint, 14 December. [Dated PDF](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.pdf) · [Citation metadata](CITATION.cff)

## Earlier editions

[**Browse earlier manuscripts, translations and DOIs**](docs/VERSIONS.md) · [Complete historical index](https://github.com/Siyuan-chat/market-crash-reachability/blob/4ca15ad838299b583c24afc17fd9d5148b7c82d9/docs/VERSIONS.md) · [Historical repository](https://github.com/Siyuan-chat/market-crash-reachability/tree/4ca15ad838299b583c24afc17fd9d5148b7c82d9)

[Report a correction](CONTRIBUTING.md) · [MIT software license](LICENSE) · [Research and third-party rights](NOTICE.md)
