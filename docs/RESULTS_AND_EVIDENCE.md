# Results and evidence

[Read the preprint](../paper/paper.pdf) · [Reproduce the results](../REPRODUCE.md) · [Lean coverage and assumptions](../formal/README.md)

| Question | Mathematical result | Evidence in this checkout |
|---|---|---|
| Can a closed share position generate a cash profit from the benchmark? | [Dissipation](../paper/paper.tex#L481-L518) rules it out under the stated cost identity. Dollar closure alone can leave share positions changed. | [Endpoint identities](../formal/Final/Endpoint.lean) |
| What can reversing a trade sequence change? | [Signed area](../paper/paper.tex#L520-L623) changes sign on reversal of a closed path. A separate asymptotic estimate connects area to terminal loss. | [Graph proof and exact trades](../formal/Final/Area.lean) · [Numerical paths](../video/model.py) |
| Can every asset lose arbitrarily much? | The [aggregate bound](../paper/paper.tex#L1123-L1133) limits common loss when the power exponent is below two. | [Barrier and ceiling](../formal/Final/Aggregate.lean) |
| How many consecutive lower closes are possible? | [Pair construction](../paper/paper.tex#L717-L735) and [exclusion](../paper/paper.tex#L1143-L1157) give a range of five to nine in the stated ten-asset setting. | [Rational intervals](../checks/rolling.py) · [Independent schedule replay](../video/global_notes.md) |
| What determines the cost of a small loss? | [Positive graph capacity](../paper/paper.tex#L736-L857) gives a square-root law under the stated constraints. Two-asset degeneracy can change the exponent. | [Exact arithmetic and numerical tests](../checks/manuscript.py) |
| How much turnover remains? | [A feasible suffix and budget exclusion](../paper/paper.tex#L914-L1021) bracket the infimum. A budget equal to that infimum requires attainment. | [Distance and Bellman identity](../formal/Final/Distance.lean) · [Residual test](../formal/Final/Endpoint.lean) |

The mathematical model gives conditional reachability statements. The numerical paths illustrate specific parameter choices. They do not estimate real-world crash probabilities.
