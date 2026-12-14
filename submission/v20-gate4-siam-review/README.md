# When Can Markets Crash Without News?
## Activity-Driven Recovery and Systemic Reachability

**Siyuan Ye** · V20 · Gate 4 · English review edition · 14 December 2026

[Read the 35-page PDF](V20_EN_SIAM_Review.pdf) · [Download editable Word](V20_EN_SIAM_Review.docx?raw=1) · [Download the LaTeX project](V20_EN_SIAM_Review_Source.zip?raw=1) · [Inspect the source](main.tex) · [SHA-256 checksums](SHA256SUMS)

The paper asks which terminal losses are possible when each asset finishes with equal dollar purchases and sales. Net dollar flow moves prices. Gross trading activity drives recovery. Both stop when trading stops.

### Reading and editing

The PDF uses the project's SIAM online review class. The Word manuscript has editable equations and tables. It uses the same section and equation numbers, although line breaks and figure positions differ. Use the PDF for page references and the equation or theorem numbers when comparing formats.

The previous [Gate 3 manuscript](../v20-gate3-activity-recovery/main.tex) remains the scientific baseline. This English revision draws on the [November review text](../../research/v20-gate3/gate4/review_source_2026-11-12/English_Full_Review_Source_SIAM_Aligned_v20.md). It clarifies hypotheses, the rate schedule and the limits of the results. Appendix D.2 counts ten transitions for nine stages, including the two endpoints. Appendix C retains eleven for the ten-stage construction.

The [scope assessment](../../research/v20-gate3/GATE3_SCIENTIFIC_CONTENT_ACCEPTANCE_2026-11-10.md) describes the outstanding questions. Analytical existence results, floating-point demonstrations and internal interval checks have different scopes. The revision carries no new claim of external verification, peer review or journal acceptance.

### Rebuild the PDF

Unpack the source ZIP in a clean directory. It includes the manuscript, bibliography, six vector figures and the complete [SIAM macro distribution](../../third_party/siam/README.md). With a full TeX installation, run the following commands from the extracted directory.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The output is `main.pdf`. All figures already use PDF, so no EPS conversion is needed. To build from a repository checkout, extract the class and bibliography style from the [complete distribution](../../third_party/siam/siamonline_250211_complete.zip) into a **separate build directory** alongside copies of this folder's `main.tex`, `references.bib` and `figures/`. The distribution contains an example bibliography with the same filename. Keep the manuscript's copy.

To check the committed files, run `sha256sum -c SHA256SUMS` in this directory. The checksums identify the downloaded files. A local TeX rebuild can change PDF metadata.

### Provenance

The [baseline commit](https://github.com/Siyuan-chat/market-crash-reachability/tree/cc9a5507e742c9db440441288249b9ad57ea85ca) supplies the six figures and the 33-entry bibliography, of which 16 works are cited. The [edition guide](../../docs/VERSIONS.md) distinguishes historical archive identifiers. When citing this working text, give its version, date and Git commit. The [repository notice](../../NOTICE.md) explains manuscript and third-party rights.
