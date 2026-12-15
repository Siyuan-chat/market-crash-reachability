# Research status

**Final manuscript R03 · 16 December 2026** · [Paper](../paper/paper.pdf) · [Notation guide](../paper/guide.pdf) · [Files and citation](VERSIONS.md)

*When Can Markets Crash Without News?* asks which losses a trading group can produce while fundamentals stay fixed and each asset’s dollar purchases and sales balance. The results establish what is possible under the stated trading rules. Estimating how often a crash occurs would also require a model of how traders choose among feasible paths.

## What remains open?

- **How far can all ten prices fall?** At the parameters of Construction I, all ten prices can fall by 50%. The aggregate bound rules out a common decline greater than about 68.38%. [Supplement §S4](../paper/supplement.tex#L499-L509) gives the bounds in log losses.
- **How many assets can close at the lower limit twice?** With the hypothetical rolling bands in §4, the maximum in a complete ten-asset market lies between five and nine. The exact maximum and the infimum of feasible rate caps for five targets remain open. [Coverage and speed](../paper/supplement.tex#L511-L521)

## How to check the results

The [evidence map](RESULTS_AND_EVIDENCE.md) connects the proofs to numerical examples, interval calculations and formal results. The [reproduction guide](../REPRODUCE.md) lists the commands for checking the [release files](../SHA256SUMS), rebuilding both PDFs and running the computations.

The [Lean project](../formal/README.md) contains 58 named theorems, including supporting lemmas. The [axiom report](../formal/axioms.txt) covers those statements under their listed assumptions. The manuscript supplies the continuous dynamics, asymptotic analysis and global existence proofs.

[Report a discrepancy](../CONTRIBUTING.md) with the result number, page and relevant assumptions.
