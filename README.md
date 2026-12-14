# When Can Markets Crash Without News?

**Siyuan Ye** · Independent Researcher · 14 December 2026 · **V22-R7 Final**

[**Read the paper · PDF, 71 pages**](submission/v22-triple-crash-criteria/V22_R7_Final.pdf) · [**Interactive project page**](https://siyuan-chat.github.io/market-crash-reachability/) · [Complete LaTeX](submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex) · [Reproduce](REPRODUCE.md) · [Cite](#citation)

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
| Can a closed dollar ledger generate a profit on a share round trip? | The [dissipation identity](submission/v22-triple-crash-criteria/main.tex#L35-L130) rules out profitable share round trips from the benchmark. Balancing dollars need not restore share holdings. |
| How many prices can close at the lower limit twice? | Under the specified rolling ±25% bands, [analytical bounds](submission/v22-triple-crash-criteria/main.tex#L235-L346) put the ten-asset maximum between five and nine. A [separate interval-verified path](video/global_notes.md) attains five. |
| How far is the current state from crisis? | A [feasible completion](submission/v22-triple-crash-criteria/main.tex#L525-L632) bounds the required additional turnover from above. Excluding insufficient budgets bounds it from below. |

[Research overview](docs/RESEARCH_OVERVIEW.md) · [Results, assumptions and evidence](docs/RESULTS_AND_EVIDENCE.md) · [Guide to the repository](docs/REPOSITORY_STRUCTURE.md)

## Reproduce the final paper

Use Python 3.11 with assertions enabled. From a current checkout, run

~~~sh
python scripts/check_revision_hashes.py
python submission/v22-triple-crash-criteria/check_v22.py
~~~

The [modular source](submission/v22-triple-crash-criteria/main.tex), [PDF build record](submission/v22-triple-crash-criteria/V22_R7_Final_PDF_BUILD.txt), [validation record](submission/v22-triple-crash-criteria/VALIDATION.md) and [reproduction guide](REPRODUCE.md) identify the exact inputs. The [Lean development](formal/README.md) covers selected historical results. The full paper is not Lean-formalized.

## Citation

Siyuan Ye (2026). *When Can Markets Crash Without News?* V22-R7 Final, 14 December. [Frozen manuscript](https://github.com/Siyuan-chat/market-crash-reachability/commit/9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1).

[Earlier editions and archive DOIs](docs/VERSIONS.md) · [English manuscript index](submission/README.md) · [Report a correction](CONTRIBUTING.md) · [MIT software license](LICENSE) · [Research and third-party rights](NOTICE.md)
