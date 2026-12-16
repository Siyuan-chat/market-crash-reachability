# When Can Markets Crash Without News?

**Siyuan Ye** · Independent Researcher · Final manuscript R03 · 16 December 2026

[Read the paper online](https://siyuan-chat.github.io/market-crash-reachability/paper.html) · [Download PDF · 70 pages](paper/paper.pdf?raw=1) · [SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7622079) · [Zenodo](https://zenodo.org/records/25283195) · [Cite](#citation)

[Search the notation guide](https://siyuan-chat.github.io/market-crash-reachability/guide-flow.html) · [Interactive experiments](https://siyuan-chat.github.io/market-crash-reachability/) · [Reproduce](#quick-reproduction) · [Download source ZIP](paper/source.zip?raw=true) · [Manuscript files](paper/README.md)

**A market can crash without news even when the trading group buys and sells equal dollar amounts of every asset.** Each sale funds a purchase. As prices recover toward fixed benchmarks, the order of those trades matters. In a ten-asset example, all prices can fall by half. A 70% fall in all ten is impossible under the same assumptions.

The [path criterion](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:path) determines whether a given sequence of trades produces a decline of the specified depth and breadth. The [turnover law](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:exact-critical) describes how much trading a small loss requires. From a partially completed path, the [distance to crisis](https://siyuan-chat.github.io/market-crash-reachability/paper.html#def:distance) measures the additional turnover needed to reach the target and balance every asset’s dollar account.

## Watch the film

[**Watch the overview · 3:20**](https://siyuan-chat.github.io/market-crash-reachability/#film) · 1080p · English narration and captions · [Download MP4](video/overview180/When-Can-Markets-Crash-Without-News.mp4?raw=1)

[![Play the eight-chapter overview of When Can Markets Crash Without News?](video/overview180/Cover.png)](https://siyuan-chat.github.io/market-crash-reachability/#film)

[00:00 · The boundary](https://siyuan-chat.github.io/market-crash-reachability/?t=0#film) · [00:16 · The trading clock](https://siyuan-chat.github.io/market-crash-reachability/?t=16#film) · [00:43 · Order and area](https://siyuan-chat.github.io/market-crash-reachability/?t=43#film) · [01:10 · The aggregate bound](https://siyuan-chat.github.io/market-crash-reachability/?t=70#film) · [01:42 · Constructing the loss](https://siyuan-chat.github.io/market-crash-reachability/?t=102#film) · [02:20 · Why p = 1 matters](https://siyuan-chat.github.io/market-crash-reachability/?t=140&cut=200#film) · [02:40 · Two lower closes](https://siyuan-chat.github.io/market-crash-reachability/?t=160&cut=200#film) · [02:54 · Distance to crisis](https://siyuan-chat.github.io/market-crash-reachability/?t=174#film)

[Transcript](https://siyuan-chat.github.io/market-crash-reachability/transcript.html) · [Derivations](https://siyuan-chat.github.io/market-crash-reachability/derivations.html) · [English subtitles](video/overview180/English.srt) · [Typeset equations](video/overview180/Equations.pdf) · [Production and checks](video/overview180/PRODUCTION.md)

<details>
<summary>Animated preview and companion film</summary>

[![Animated preview of the overview](video/overview180/Preview.gif)](https://siyuan-chat.github.io/market-crash-reachability/#film)

**Earlier companion film · 3:08** · [Production files](video/README.md)

https://github.com/user-attachments/assets/a6363537-bde4-400d-98b8-fbb816449eb2

</details>

## Watch by section

The [nine short films](https://siyuan-chat.github.io/market-crash-reachability/#episodes) can be watched independently. The prologue draws on [§1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:intro) and Appendix A. The reading links below follow the final manuscript.

| Section | Watch | Read | Explore |
|---|---|---|---|
| 00 · Prologue | [Why can prices move without news?](https://siyuan-chat.github.io/market-crash-reachability/?episode=00#series) | [Appendix A](https://siyuan-chat.github.io/market-crash-reachability/paper.html#app:scope) | [Prior work](https://siyuan-chat.github.io/market-crash-reachability/#prior-work) |
| 01 · §1 | [Can every price fall without news?](https://siyuan-chat.github.io/market-crash-reachability/?episode=01#series) | [§1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:intro) | [Nine transfers](https://siyuan-chat.github.io/market-crash-reachability/#trades) |
| 02 · §2 | [Why can equal purchases and sales leave a loss?](https://siyuan-chat.github.io/market-crash-reachability/?episode=02#series) | [§2](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:model) | [Activity clock](https://siyuan-chat.github.io/market-crash-reachability/#activity) |
| 03 · §3 | [What changes when trades run in reverse?](https://siyuan-chat.github.io/market-crash-reachability/?episode=03#series) | [§3](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:path) | [Replay B · 2¢](https://siyuan-chat.github.io/market-crash-reachability/?schedule=sequential&cents=2&asset=B#trades) |
| 04 · §4 | [Why is p = 1 the dividing line?](https://siyuan-chat.github.io/market-crash-reachability/?episode=04#series) | [§4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:examples) · [Theorem 4.1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:critical) | [Common loss](https://siyuan-chat.github.io/market-crash-reachability/#bound) |
| 05 · §5 | [How much trading does a loss require?](https://siyuan-chat.github.io/market-crash-reachability/?episode=05#series) | [§5](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:unified) | [Graph capacity](https://siyuan-chat.github.io/market-crash-reachability/#network) |
| 06 · §6 | [What if prices recover while trading stops?](https://siyuan-chat.github.io/market-crash-reachability/?episode=06#series) | [§6](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:robustness-summary) | [Trading networks](https://siyuan-chat.github.io/market-crash-reachability/#network) |
| 07 · §7 | [Can identical prices hide different distances?](https://siyuan-chat.github.io/market-crash-reachability/?episode=07#series) | [§7](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:distance) · [Table S1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#tab:distance) | [Remaining cost](https://siyuan-chat.github.io/market-crash-reachability/#distance) |
| 08 · §8 | [What can the model tell us about a crash?](https://siyuan-chat.github.io/market-crash-reachability/?episode=08#series) | [§8](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:discussion) · [Eq. (S4.2)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:open-coverage-bracket) | [Open problems](https://siyuan-chat.github.io/market-crash-reachability/#open) |

## Where this paper fits

[Romer (1993)](https://eml.berkeley.edu/~dromer/papers/DRomer_AER1993.pdf) showed how trading itself can reveal information without outside news. [Gennotte and Leland (1990)](https://ideas.repec.org/a/aea/aecrev/v80y1990i5p999-1021.html) showed how hedging can contribute to a crash when investors learn from prices.

[Obizhaeva and Wang (2013)](https://doi.org/10.1016/j.finmar.2012.09.001) studied how liquidity recovers after trades. [Gatheral (2010)](https://doi.org/10.1080/14697680903373692) asked how impact and decay must fit together for round trips to have nonnegative expected costs.

Here, fundamental benchmarks stay fixed. A group of traders funds every purchase with a sale and ends with zero net dollar flow in each asset. Which losses can those trades produce, and how much trading do they require?

[Explore the sources by question](docs/RELATED_WORK.md) · [Related work in the introduction](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:intro)

## Main results and evidence

| Finding | Final manuscript | Supporting material |
|---|---|---|
| Starting at the benchmark with no external cash flows, a group that restores all share positions cannot make a cash profit. | [Corollary 2.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:dissipation) | [Lean proof of the cost identity](formal/Final/Endpoint.lean) |
| Reversing nine small transfers can turn three losses into three gains. | [Area expansion (3.6)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:log-area) and [Corollary C.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:reversal) | [Lean proof for discrete area](formal/Final/Area.lean) · [Price replay](video/model.py#L23-L60) |
| Full-coverage area capacity is positive exactly when every component of a bidirectional graph has at least three vertices. | [Corollary 5.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:topology-capacity) and [turnover law (5.6)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:exact-critical) | [Finite graph proof](formal/Final/Area.lean) · [Manuscript checks](paper/verify_manuscript.py) |
| The aggregate barrier limits losses shared by every asset. | [Theorem B.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:aggregate) | [Lean proof under continuity and integrated balance](formal/Final/Aggregate.lean) |
| All ten prices can halve with finite resources. | [Construction I, Theorem F.3](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:tenhalf) | [Numerical trial, Figure S3](https://siyuan-chat.github.io/market-crash-reachability/paper.html#fig:ten-trial) · [Replay](video/global_paths.py#L129-L133) · [Inequality checks](paper/verify_global_constructions.py) |
| In a complete ten-asset market with a nonnegative power exponent, nine prices can approach zero with fixed resources for some recovery strength exactly when the exponent is below one. | [Theorem 4.1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:critical) and [Construction II](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:conII) | [Numerical trials, Figure S4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#fig:nine-trial) · [Replay](video/global_paths.py#L134-L140) · [Constants](paper/verify_global_constructions.py) |
| Under hypothetical rolling ±25% bands, five of ten assets can close at the lower limit twice. At most nine can do so. | [Pair construction](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:conIII) and [Corollary 4.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:breadth) | [Interval verification, Theorem S2.1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:two) · [Five-target certificate](paper/certify_five_targets.py) |
| After eight transfers in the three-asset example, exactly two cents of additional trading suffice. | [Budget test, Theorem 7.3](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:budget) and [Table S1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#tab:distance) | [Prefix calculations](video/model.py#L82-L130) · [Lean proof on the infimum](formal/Final/Distance.lean) |

[Evidence by result](docs/RESULTS_AND_EVIDENCE.md) · [Research status](docs/STATUS.md) · [Main LaTeX file](paper/paper.tex) · [Supplement](paper/supplement.tex)

## Mathematical framework

**Which trades count?** The specified group transfers dollars between assets. Count each transfer once in paired turnover $M$. For asset $i$, $X_i$ records purchases minus sales in dollars and $A_i$ records their sum. The price $S_i$ starts at the fixed benchmark $F$ and follows the [activity-driven law (2.1)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:model)

$$
\mathrm d S_i=\frac{g(S_i)}{S_i}\,\mathrm d X_i-\kappa(S_i-F)\,\mathrm d A_i.
$$

When the group stops trading, the baseline price stands still. Buying and selling equal dollar amounts closes the ledger, $X_i(T)=0$, but at different prices those amounts buy and sell different numbers of shares.

**Why does order matter?** The [generalized price coordinate (2.7)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:coords) $\Phi(S)=\int_F^S v/g(v)\,\mathrm dv$ separates the signed flow from recovery. After dollar closure, the leading term of log loss $L_i(T)=\log(F/S_i(T))$ at small turnover is proportional to a [signed area (3.6)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:log-area).

$$
L_i(T)=\frac{\kappa}{D_F}\int_0^T X_i\,\mathrm d A_i+O(M^3),
\qquad D_F=\frac{F^2}{g(F)}.
$$

Reversing the order flips the area exactly. The approximation to price loss improves as the trades shrink. [Compare both orders](https://siyuan-chat.github.io/market-crash-reachability/#trades).

**How far can prices fall together?** For the power response $g(S)=\eta(S/F)^p$ with $p<2$, set $x_i=S_i/F$. Direct trade effects cancel in the sum below. [The aggregate bound (B.3)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:aggregate) keeps the sum at or above one. If every log loss is at least $\delta$, then

$$
1\leq\sum_{i=1}^N x_i(T)^{2-p}\leq N e^{-(2-p)\delta}
\quad\Longrightarrow\quad \delta\leq\frac{\log N}{2-p}.
$$

With ten assets and $p=0$, ten prices at 30% of their starting values would give a sum of only $0.9$. [Explore the bound](https://siyuan-chat.github.io/market-crash-reachability/#bound).

**How much turnover?** In the homogeneous model, fix a bidirectional graph $G$ with positive area capacity $\Gamma_\alpha(G)$ and a positive horizon. Under the assumptions of [Theorem 5.5](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:exact-critical), the [small-target law (5.6)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:exact-critical) as $\delta$ tends to zero is

$$
M_{\mathrm{crit}}=\sqrt{\frac{D_F}{\kappa\Gamma_\alpha(G)}}\,\sqrt{\delta}+O(\delta).
$$

At half coverage in a [two-asset model (Corollary 5.6)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:degenerate), the turnover exponent is one third for $0\leq p<1$ and one quarter for $p=1$. [Section 6](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:robustness-summary) examines recovery during pauses and shows how unequal calendar-time rates can change the scaling.

**How far from crisis?** The target requires both the mean log loss and the $k$th largest log loss to reach $\delta$, with $k=\lceil\alpha N\rceil$. The [distance (7.1)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:distance) is the infimum of additional paired turnover among continuations that reach the target, close all ledgers and obey the remaining constraints. If none exists, it is infinite. A budget equal to the infimum works only if a path attains it. [Step through the example](https://siyuan-chat.github.io/market-crash-reachability/#distance).

## Quick reproduction

[![Final manuscript checks](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/paper.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/paper.yml) [![Lean checks](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/lean.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/lean.yml) [![Research homepage](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml/badge.svg)](https://github.com/Siyuan-chat/market-crash-reachability/actions/workflows/pages.yml)

For a local build, follow the [setup instructions](REPRODUCE.md) for Python and LaTeX. Run these commands from the repository root.

~~~sh
python checks/release.py
python paper/verify_manuscript.py
python paper/verify_global_constructions.py
python paper/verify_rolling.py
python paper/certify_five_targets.py
python checks/typeset.py
~~~

The checks cover [file integrity](SHA256SUMS), manuscript calculations, construction bounds and the two-session example. The last command rebuilds both the paper and the notation guide.

[Source ZIP](paper/source.zip?raw=true) · [Reproduction guide](REPRODUCE.md) · [Website](site/README.md) · [Short films](video/series/README.md)

## Formal verification

The [Lean project](formal/README.md) checks 58 named results, including supporting lemmas, under the assumptions listed for each module. The [final manuscript](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:discussion) gives analytic proofs of the continuous dynamics, asymptotics and global constructions. [Audit the axioms](formal/axioms.txt) or [rebuild the project](formal/README.md#rebuild).

## Open problems

These four questions come from [Supplement S4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:open-sharpness). Write $K=\kappa D_F$. In [class C₀ (Definition 2.1)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#def:controls) a group can buy and sell the same asset simultaneously. In C₁ it trades each active asset in only one direction at almost every instant.

| Question | What the paper establishes |
|---|---|
| What is the sharp common loss in the halving model? | [Bound (S4.1)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:open-all-bracket) places the supremum between $\log 2$ and $\tfrac12\log 10$ for ten assets with $p=0$, $F=\eta=1$ and $K_0=4\times10^{-18}$ along positive, dollar-closed $\mathsf C_0$ paths with finite turnover and gross sales. |
| Can the same six or more assets close at the lower limit twice? | [Bound (S4.2)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:open-coverage-bracket) places the maximum between five and nine. The ten-asset example has rolling ±25% limits, $p=0$, $K=2$ and finite turnover, inventories and gross share rates in $\mathsf C_1$. |
| What is the lowest gross share rate cap that allows five such assets? | [Bound (S4.3)](https://siyuan-chat.github.io/market-crash-reachability/paper.html#eq:open-speed-bracket) gives a positive lower bound and an upper bound below $0.133$ shares per unit time using the resources in [Theorem S2.1](https://siyuan-chat.github.io/market-crash-reachability/paper.html#thm:two). |
| Which transfer sequences attain or approach a graph’s area capacity? | [Corollary 5.4](https://siyuan-chat.github.io/market-crash-reachability/paper.html#cor:topology-capacity) determines when capacity is positive. Its [value and optimal order](https://siyuan-chat.github.io/market-crash-reachability/paper.html#sec:open-sharpness) for individual graphs generally remain open. |

[Discuss an open problem](https://github.com/Siyuan-chat/market-crash-reachability/issues) · [Report a correction](CONTRIBUTING.md)

## Citation

[Siyuan Ye](https://github.com/Siyuan-chat) (2026). *When Can Markets Crash Without News?* Final manuscript, 16 December 2026. [PDF](paper/paper.pdf) · [Software and preferred citation](CITATION.cff)

SSRN [10.2139/ssrn.7622079](https://doi.org/10.2139/ssrn.7622079) · Zenodo R03 [10.5281/zenodo.25283195](https://doi.org/10.5281/zenodo.25283195)

<details>
<summary>BibTeX for the final manuscript</summary>

~~~bibtex
@unpublished{Ye2026MarketCrash,
  author = {Ye, Siyuan},
  title  = {When Can Markets Crash Without News?},
  year   = {2026},
  month  = dec,
  note   = {Final manuscript, 16 December 2026},
  url    = {https://github.com/Siyuan-chat/market-crash-reachability/blob/main/paper/paper.pdf}
}
~~~

</details>

## Rights and corrections

[Report a correction](CONTRIBUTING.md) · [MIT software license](LICENSE) · [Research and third-party rights](NOTICE.md)
