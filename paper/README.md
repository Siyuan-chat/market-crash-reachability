# When Can Markets Crash Without News?

Siyuan Ye · Final manuscript R03 · 16 December 2026

The paper uses A4 pages with 11 pt Latin Modern, 28 mm margins, AMS theorem environments and the abbrv BibTeX style. The theorem and equation numbers include the section so that the main text and appendices can be read together.

## Build the manuscript

The main file is paper.tex. Appendix A.2 (mechanics.tex) connects the financial and mechanical variables. Appendix H (core_notation.tex) lists the principal symbols. Supplementary Sections S1–S5 (supplement.tex) follow the main paper in the same PDF to keep internal links live. The separate notation guide uses guide.tex, notation.tex, notation_main.tex, notation_be.tex and notation_fgh.tex.

Use a TeX distribution with pdfLaTeX, BibTeX, Latin Modern, TikZ and PGFPlots 1.18. All six external figures are included. Figures 1 and 2 are drawn by PGFPlots inside the paper. From this folder run

```
python build.py
```

The script typesets in the build directory and writes paper.pdf and guide.pdf alongside their source files. With TeX alone, run the following commands in the source folder.

```
pdflatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

Repeat the last command if LaTeX requests a further pass. For the companion guide, run pdfLaTeX on guide.tex until page references stabilize. The bibliography is in references.bib. DOI metadata is retained and each DOI is typeset once using a linked note, since abbrv ignores the DOI field.

## Reproduce the computations

Use Python 3.11 with assertions enabled. The first three commands below use only the standard library. The fourth uses mpmath 1.3.0. The last one requires NumPy 2.1.3, SciPy 1.14.1, pdfLaTeX and the standalone class.

```
python verify_manuscript.py
python verify_global_constructions.py
python verify_rolling.py
python certify_five_targets.py
python figures/draw_figures.py
```

The two interval programs write separate JSON certificates for the five-target schedule of Theorem S2.1. This differs from the analytical Construction III in Appendix F. The figure script regenerates Figures S1–S6, including the numerical paths used in Table S3. Run the build again to incorporate regenerated figures. Last digits of floating-point residuals depend on the numerical environment.


## Code, proofs and videos

The [public repository](https://github.com/Siyuan-chat/market-crash-reachability) includes the [Lean 4 project](https://github.com/Siyuan-chat/market-crash-reachability/tree/main/formal). Its module guide gives the assumptions and scope of 58 named results, including supporting lemmas. The [research page](https://siyuan-chat.github.io/market-crash-reachability/#film) offers an overview film, chapter videos and interactive examples.

The software license covers the programs. The author retains copyright in the manuscript, bibliography and figures.
