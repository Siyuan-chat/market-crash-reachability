# When Can Markets Crash Without News?

*Activity-Driven Recovery and Systemic Reachability*

**Siyuan Ye** · Independent Researcher · Frozen preprint · 14 December 2026

[Read the paper · 71 pages](paper/paper.pdf) · [Interactive experiments](https://siyuan-chat.github.io/market-crash-reachability/) · [Reproduce](REPRODUCE.md) · [Cite](#citation)

Can every price fall when fundamentals stay fixed and a trading group buys and sells the same dollar amount of each asset?

**Yes.** In one ten-asset construction, every price falls by half. A 70% decline in all ten is impossible under those same assumptions.

Each purchase is funded by an equal sale. Each price recovers toward its fixed benchmark only as the group trades that asset.

The paper asks which losses are reachable, how much turnover they require, and how much additional trading could reach a specified loss from the current state.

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

## Watch by section

The [nine short films](https://siyuan-chat.github.io/market-crash-reachability/#episodes) can be watched independently. The prologue draws on [§1](paper/paper.pdf#page=1) and Appendix A. Each remaining film follows one section of the paper.

| Section | Watch | Read | Explore |
|---|---|---|---|
| 00 · Prologue | [Why can prices move without news?](https://siyuan-chat.github.io/market-crash-reachability/?episode=00#series) | [Appendix A](paper/paper.pdf#page=20) | [Prior work](https://siyuan-chat.github.io/market-crash-reachability/#prior-work) |
| 01 · §1 | [Can every price fall without news?](https://siyuan-chat.github.io/market-crash-reachability/?episode=01#series) | [§1](paper/paper.pdf#page=1) | [Nine transfers](https://siyuan-chat.github.io/market-crash-reachability/#trades) |
| 02 · §2 | [Why can equal purchases and sales leave a loss?](https://siyuan-chat.github.io/market-crash-reachability/?episode=02#series) | [§2](paper/paper.pdf#page=2) | [Activity clock](https://siyuan-chat.github.io/market-crash-reachability/#activity) |
| 03 · §3 | [What changes when trades run in reverse?](https://siyuan-chat.github.io/market-crash-reachability/?episode=03#series) | [§3](paper/paper.pdf#page=4) | [Replay B · 2¢](https://siyuan-chat.github.io/market-crash-reachability/?schedule=sequential&cents=2&asset=B#trades) |
| 04 · §4 | [How far can all ten prices fall?](https://siyuan-chat.github.io/market-crash-reachability/?episode=04#series) | [§4](paper/paper.pdf#page=8) | [Common loss](https://siyuan-chat.github.io/market-crash-reachability/#bound) |
| 05 · §5 | [How much trading does a loss require?](https://siyuan-chat.github.io/market-crash-reachability/?episode=05#series) | [§5](paper/paper.pdf#page=11) | [Graph capacity](https://siyuan-chat.github.io/market-crash-reachability/#network) |
| 06 · §6 | [What if prices recover while trading stops?](https://siyuan-chat.github.io/market-crash-reachability/?episode=06#series) | [§6](paper/paper.pdf#page=14) | [Trading networks](https://siyuan-chat.github.io/market-crash-reachability/#network) |
| 07 · §7 | [Why are exactly two cents enough?](https://siyuan-chat.github.io/market-crash-reachability/?episode=07#series) | [§7](paper/paper.pdf#page=16) | [Remaining cost](https://siyuan-chat.github.io/market-crash-reachability/#distance) |
| 08 · §8 | [What can the model tell us about a crash?](https://siyuan-chat.github.io/market-crash-reachability/?episode=08#series) | [§8](paper/paper.pdf#page=19) | [Open problems](https://siyuan-chat.github.io/market-crash-reachability/#open) |

## Where this paper fits

[Romer (1993)](https://eml.berkeley.edu/~dromer/papers/DRomer_AER1993.pdf) showed how trading itself can reveal information without outside news. [Gennotte and Leland (1990)](https://ideas.repec.org/a/aea/aecrev/v80y1990i5p999-1021.html) showed how hedging can contribute to a crash when investors learn from prices.

[Obizhaeva and Wang (2013)](https://doi.org/10.1016/j.finmar.2012.09.001) studied how liquidity recovers after trades. [Gatheral (2010)](https://doi.org/10.1080/14697680903373692) asked how impact and decay must fit together for round trips to have nonnegative expected costs.

Here, fundamental benchmarks stay fixed. A group of traders funds every purchase with a sale and ends with zero net dollar flow in each asset. Which losses can those trades produce, and how much trading do they require?

[Explore the sources by question](docs/RELATED_WORK.md) · [Related work in Appendix A](paper/paper.tex#L1044-L1045)

## Main results and evidence

| Finding | Proof in the paper | Supporting evidence |
|---|---|---|
| From the benchmark, restoring all shares cannot generate a cash profit. | [Dissipation](paper/paper.tex#L504-L518) | [Lean on the cost identity](formal/Final/Endpoint.lean) |
| Reversing nine transfers can turn three losses into three gains. | [Area expansion](paper/paper.tex#L554-L573) and [reversal](paper/paper.tex#L1575-L1582) | [Discrete area in Lean](formal/Final/Area.lean) · [Price replay](video/model.py#L23-L60) |
| Full-coverage area capacity is positive exactly when every component of a bidirectional graph has at least three vertices. | [Graph criterion](paper/paper.tex#L594-L622) and [turnover law](paper/paper.tex#L793-L817) | [Finite graph proof](formal/Final/Area.lean) · [Regression tests](checks/manuscript.py#L232-L274) |
| The aggregate barrier limits losses shared by every asset. | [Common-loss ceiling](paper/paper.tex#L1123-L1133) | [Lean under continuity and integrated balance](formal/Final/Aggregate.lean) |
| All ten prices can halve with finite resources. | [Construction I](paper/paper.tex#L1949-L1969) | [Inequality checks](checks/construction.py) · [Numerical trial](video/global_paths.py#L129-L133) |
| Nine prices can approach zero while the tenth carries the remaining weight. | [Construction II](paper/paper.tex#L1970-L2030) and [exponent classification](paper/paper.tex#L675-L697) | [Constants](checks/construction.py) · [Numerical trials](video/global_paths.py#L134-L140) |
| Five of ten assets can close at the lower limit twice under hypothetical rolling ±25% bands. At most nine can do so. | [Pair construction](paper/paper.tex#L2083-L2142) and [bounds](paper/paper.tex#L727-L732) | [Separate interval-checked example](paper/paper.tex#L2332-L2378) · [Rational arithmetic](checks/rolling.py) |
| After eight transfers in the three-asset example, exactly two cents of additional trading suffice. | [Distance bounds](paper/paper.tex#L1845-L1875) and [example](paper/paper.tex#L991-L1020) | [Prefix calculations](video/model.py#L82-L130) · [Lean on the infimum](formal/Final/Distance.lean) |

[Full evidence map](docs/RESULTS_AND_EVIDENCE.md) · [Complete LaTeX](paper/paper.tex) · [Research status](docs/STATUS.md)

## Mathematical framework

**Which trades count?** The specified group transfers dollars between assets. Count each transfer once in paired turnover $M$. For asset $i$, $X_i$ records purchases minus sales in dollars and $A_i$ records their sum. The price $S_i$ starts at the fixed benchmark $F$ and follows the [activity-driven law](paper/paper.tex#L426-L440)

$$
\mathrm d S_i=\frac{g(S_i)}{S_i}\,\mathrm d X_i-\kappa(S_i-F)\,\mathrm d A_i.
$$

When the group stops trading, the baseline price stands still. Buying and selling equal dollar amounts closes the ledger, $X_i(T)=0$, but at different prices those amounts buy and sell different numbers of shares.

**Why does order matter?** The [generalized price coordinate](paper/paper.tex#L472-L488) $\Phi(S)=\int_F^S v/g(v)\,\mathrm dv$ separates the signed flow from recovery. After dollar closure, the leading term of log loss $L_i(T)=\log(F/S_i(T))$ at small turnover is proportional to a signed area.

$$
L_i(T)=\frac{\kappa}{D_F}\int_0^T X_i\,\mathrm d A_i+O(M^3),
\qquad D_F=\frac{F^2}{g(F)}.
$$

Reversing the order flips the area exactly. The approximation to price loss improves as the trades shrink. [Compare both orders](https://siyuan-chat.github.io/market-crash-reachability/#trades).

**How far can prices fall together?** For the power response $g(S)=\eta(S/F)^p$ with $p<2$, set $x_i=S_i/F$. Direct trade effects cancel in the sum below. Recovery prevents it from crossing below one. If every log loss is at least $\delta$, then

$$
1\leq\sum_{i=1}^N x_i(T)^{2-p}\leq N e^{-(2-p)\delta}
\quad\Longrightarrow\quad \delta\leq\frac{\log N}{2-p}.
$$

With ten assets and $p=0$, ten prices at 30% of their starting values would give a sum of only $0.9$. [Explore the bound](https://siyuan-chat.github.io/market-crash-reachability/#bound).

**How much turnover?** In the homogeneous model, with positive area capacity and no binding intermediate price equalities or session rules, the [small-target law](paper/paper.tex#L793-L805) is

$$
M_{\mathrm{crit}}=\sqrt{\frac{D_F}{\kappa\Gamma_\alpha}}\,\sqrt{\delta}+O(\delta).
$$

At half coverage in a [two-asset example](paper/paper.tex#L839-L848), the turnover exponent is one third for $0\leq p<1$ and one quarter for $p=1$. [Section 6](paper/paper.tex#L858-L911) examines recovery during pauses and shows how unequal calendar-time rates can change the scaling.

**How far from crisis?** The target requires both the mean log loss and the $k$th largest log loss to reach $\delta$, with $k=\lceil\alpha N\rceil$. The [distance](paper/paper.tex#L917-L940) is the infimum of additional paired turnover among continuations that reach the target, close all ledgers and obey the remaining constraints. If none exists, it is infinite. A budget equal to the infimum works only if a path attains it. [Step through the example](https://siyuan-chat.github.io/market-crash-reachability/#distance).

## Quick reproduction

[![Frozen preprint checks](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/paper.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/paper.yml) [![Lean checks](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/lean.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/lean.yml) [![Research homepage](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml)

Run these commands in a fresh directory with Python 3.11 and assertions enabled. The four checks use only the standard library.

~~~sh
git clone --branch frozen-2026-12-14 --depth 1 https://github.com/Siyuan-chat/market-crash-reachability.git preprint
cd preprint
python checks/freeze.py
python checks/manuscript.py
python checks/construction.py
python checks/rolling.py
~~~

In order, these verify [file integrity](SHA256SUMS), run manuscript and model regressions, check the explicit construction constants, and use rational intervals to check the rolling-limit example. The final command writes `independent_c1_certificate.json` in the working directory.

[Full reproduction and LaTeX build](REPRODUCE.md) · [Frozen snapshot](https://github.com/Siyuan-chat/market-crash-reachability/tree/frozen-2026-12-14)

For the updated [website](site/README.md) and [short films](video/series/README.md), use a separate checkout of the current presentation branch.

## Formal verification

The [Lean project](formal/README.md) checks 58 named theorems, including supporting lemmas, under the assumptions listed for each module. The continuous dynamics, full asymptotic argument and global constructions rely on the analytic proofs in the paper. [Audit the axioms](formal/axioms.txt) or [rebuild the project](formal/README.md#rebuild).

## Open problems

The preprint leaves four questions for further research. Write $K=\kappa D_F$. In [class C₀](paper/paper.tex#L435-L440) a group can buy and sell the same asset simultaneously. In C₁ it trades each active asset in only one direction at almost every instant.

| Question | What the paper establishes |
|---|---|
| What is the sharp common loss in the halving model? | [For ten assets](paper/paper.tex#L2506-L2516) with $p=0$, $F=\eta=1$ and $K_0=4\times10^{-18}$, the largest common log loss in the supremum sense lies between $\log 2$ and $\tfrac12\log 10$ for positive, dollar-closed $\mathsf C_0$ paths with finite turnover and gross sales. |
| Can the same six or more assets close at the lower limit twice? | [Five are attainable. Ten are impossible. Six through nine remain open.](paper/paper.tex#L2518-L2523) The ten-asset example has rolling ±25% limits, $p=0$, $K=2$ and finite turnover, inventories and gross share rates in $\mathsf C_1$. |
| Which transfer sequences attain or approach a graph’s area capacity? | [Positivity is classified](paper/paper.tex#L781-L791). The [value and optimal order](paper/paper.tex#L2501-L2505) for individual graphs remain to be worked out in general. |
| How efficiently can we bound remaining turnover in large markets? | [A budget can exclude a target](paper/paper.tex#L984-L988), and a feasible continuation gives an upper bound. [Computing sharp bounds](paper/paper.tex#L1022-L1025) remains a research direction. |

[Discuss an open problem](https://github.com/Siyuan-chat/market-crash-reachability/issues) · [Report a correction](CONTRIBUTING.md)

## Citation

[Siyuan Ye](https://github.com/Siyuan-chat) (2026). *When Can Markets Crash Without News?* Frozen preprint, 14 December. [Dated PDF](https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.pdf) · [Software and preferred citation](CITATION.cff)

<details>
<summary>BibTeX for the preprint</summary>

~~~bibtex
@unpublished{Ye2026MarketCrash,
  author = {Ye, Siyuan},
  title  = {When Can Markets Crash Without News?},
  year   = {2026},
  month  = dec,
  note   = {Frozen preprint, 14 December 2026},
  url    = {https://github.com/Siyuan-chat/market-crash-reachability/blob/frozen-2026-12-14/paper/paper.pdf}
}
~~~

</details>

## Earlier editions and rights

[**Browse earlier manuscripts, translations and DOIs**](docs/VERSIONS.md) · [Complete historical index](https://github.com/Siyuan-chat/market-crash-reachability/blob/4ca15ad838299b583c24afc17fd9d5148b7c82d9/docs/VERSIONS.md) · [Historical repository](https://github.com/Siyuan-chat/market-crash-reachability/tree/4ca15ad838299b583c24afc17fd9d5148b7c82d9)

[Report a correction](CONTRIBUTING.md) · [MIT software license](LICENSE) · [Research and third-party rights](NOTICE.md)
