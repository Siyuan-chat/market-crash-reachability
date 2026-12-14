# V22 internal validation record

Baseline: V21 commit 389f282a46bef2b1e03bb787b65bc92e29b7a822. V22 is a source-level working revision, not a final typeset release.

## Checks performed in the revision environment

- Static source audit on the full concatenated V21/V22 sources: 147 original labels preserved; 178 revised labels, no duplicates or unresolved references; all 43 original statement blocks and 38 original proof blocks preserved verbatim, now 53 and 45 respectively. Original cited keys retained, no unknown citation keys. New abstract approximately 197 words. Environment counts balanced. See SOURCE_AUDIT.json.
- Exact arithmetic: the nine-transfer forward triangle has all three signed areas +1 at unit edge amount; reversing order gives all three -1, with equal activity 6 and exact zero ledgers.
- Numerical checks using a local standalone reproduction of the equations in check_v22.py: 6 exponents, 3 recovery parameters, 3 small transfer amounts and both orders = 108 path executions. All forward terminal prices fell and all reversed terminal prices rose. Direct recovery and history-kernel integrations agreed; maximum absolute identity residual about 3.30e-15. The largest observed cubic remainder divided by the explicit analytical bound was about 0.194. Nine independent quadrature checks of the plotted recovery-adjusted resource primitives passed. Numerical tests are not proofs or certified interval arithmetic.
- The two new analytical figure layouts compiled with local pdfLaTeX in an isolated article document and the resulting page was visually inspected; no overfull box or TeX error was detected in that isolated build.
- A preliminary numerical test used an arbitrary bound of 100 on the remainder divided by z^3. One test exceeded it (about 103.1); this is not a failure of the asymptotic order theorem. The regression test was corrected to use the explicit local derivative bound derived from the theorem and the updated grid passed (maximum observed normalized cubic residual about 112.46).

## Outstanding acceptance

The environment could not clone GitHub (network DNS unavailable) or obtain the pinned SIAM class, inherited binary figures and BibTeX executable together. Therefore no full manuscript compilation, full-page visual inspection, or new PDF/Word deliverable is claimed here. Run the repository regression checks and the authentic SIAM build in a repository checkout. CI status must be inspected before labeling V22 render-verified. No prior V21 interval witness has been recertified, and no new independent formal verification or peer review is claimed.
