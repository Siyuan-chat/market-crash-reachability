# When Can Markets Crash Without News?

**Siyuan Ye** · Independent Researcher · 14 December 2026 · **Frozen preprint**

[**Read the paper · PDF, 71 pages**](paper/paper.pdf) · [**Interactive project page**](https://siyuan-chat.github.io/market-crash-reachability/) · [Complete LaTeX](paper/paper.tex) · [Reproduce](REPRODUCE.md) · [Lean checks](formal/README.md) · [Cite](#citation) · [**Earlier editions**](docs/VERSIONS.md)

Can every asset finish lower when fundamentals stay fixed and each asset has exactly as many dollars bought as sold? **Yes, under the trading rules studied here.** Each sale funds an equal purchase. Subsequent trades also let earlier price changes decay. Reversing the same nine transfers can turn a loss on all three assets into a gain on all three.

The paper asks which losses are reachable, how much turnover they require and which targets are impossible. The conclusions are conditional on the impact law and execution constraints. They give no estimate of crash probability.

## Watch the film

**3:08 · 1080p · English narration and captions** &nbsp; [Open the chapter player](https://siyuan-chat.github.io/market-crash-reachability/#film) · [Download MP4](video/When-Can-Markets-Crash-Without-News.mp4?raw=1)

https://github.com/user-attachments/assets/dd9e5f40-3455-4f05-9e71-8155fc0d1b1a

[00:15 · Trade order](https://siyuan-chat.github.io/market-crash-reachability/?t=15#film) · [00:50 · N-asset bound](https://siyuan-chat.github.io/market-crash-reachability/?t=50#film) · [01:25 · Ten-asset construction](https://siyuan-chat.github.io/market-crash-reachability/?t=85#film) · [02:04 · Rolling limits](https://siyuan-chat.github.io/market-crash-reachability/?t=124#film) · [02:53 · Distance to crisis](https://siyuan-chat.github.io/market-crash-reachability/?t=173#film)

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

Here $\kappa$ sets recovery strength and $D_F$ is the benchmark depth scale. Positive graph capacity gives a sharp square-root law for the minimum turnover needed to reach a small target. In degenerate two-asset cases the exponent can change to one third or one quarter.

For the power law with $p<2$, write $x_i=S_i/F$. Paired transfers cancel in the aggregate $Q=\sum_i x_i^{2-p}$. Recovery prevents $Q$ from crossing below one. If all $N$ assets lose at least $\delta$ in log terms, then

$$
1\le Q(T)\le N e^{-(2-p)\delta}
\quad\Longrightarrow\quad
\delta\le\frac{\log N}{2-p}.
$$

The bound limits the loss **shared by all assets**. A construction at $p=0$ brings all ten normalized prices to one half under the paper's stated resources. A different construction sends nine prices arbitrarily close to zero.

| Question | Result and evidence |
|---|---|
| Can a closed dollar ledger generate a profit on a share round trip? | The [dissipation identity](paper/paper.tex#L481-L518) rules out profitable share round trips from the benchmark. Balancing dollars need not restore share holdings. |
| How many prices can close at the lower limit twice? | Under the specified rolling ±25% bands, [analytical bounds](paper/paper.tex#L717-L735) put the ten-asset maximum between five and nine. A [separate interval-verified path](video/global_notes.md) attains five. |
| How far is the current state from crisis? | A [feasible completion](paper/paper.tex#L914-L1021) bounds the required additional turnover from above. Excluding insufficient budgets bounds it from below. |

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
