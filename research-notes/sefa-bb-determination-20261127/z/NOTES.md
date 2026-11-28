# Z1480 ordinary metatheory paper

Z1480-SEFA.tex is the editable manuscript. The statement fixes a single numeral-substitution function and an ordinary first-order proof predicate for Zermelo set theory with Foundation and full Separation. The proof quantifies over all metatheoretic numbers. It needs no arithmetic-soundness premise for Z.

The forward direction has three uses of syntax that should remain distinct in any revision. Ordinary consistency implies the actual absence of a Z1480 halting history, by the direct machine calibration. Bounded arithmetic proves uniformly that a negative finite simulation yields a Z-proof of the concrete numeral simulation statement. An alleged Z-proof of a Busy Beaver value then yields a Z-proof of its own consistency. The formalized second incompleteness proof converts that proof code into an ordinary Z-refutation. The converse uses explosion with the fixed value zero.

The machine relation is the two-way, two-symbol step-count convention with one separate halt control. The stronger NF + AxCount machines are outside the proof. The archived machine proof establishes the older PRA statement. The elementary strengthening uses the ordinary flat formula-list coding and the explicit witness majorants in the companion ordinary-calibration.md.

## Replay and rebuild

From this directory run

```sh
node replay.mjs
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Z1480-SEFA.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Z1480-SEFA.tex
```

The first command uses the literal table, raw transitions, covered-row mask and raw-to-literal map supplied alongside the paper. It checks the pinned hash, the row/order/target convention, all 3,022 covered equations, the start and unique covered halt, and rejection of a changed first write. It checks the quotient arithmetic. The general coverage, ordinary proof coding conventions and proof transformations are justified in the manuscripts. The full running proof-calibration source is adjacent in the original workspace at z1618-20261127 and z-champion-next; its archived return/kernel comparison uses compare.mjs. No state search is needed to read the paper or replay its literal control equations.

The PDF was typeset from the TeX manuscript with MiKTeX pdfLaTeX. The packet supplies a paper proof, with no kernel-checked formalization of the complete metatheoretic equivalence.


