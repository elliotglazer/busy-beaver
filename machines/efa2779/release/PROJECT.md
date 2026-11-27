# EFA2779 frozen release target

Version efa2779-efa-v2.0, 27 November 2026. Private destination: elliotglazer/busy-beaver.

The target is EFA proving ordinary Con(EFA1) if and only if the literal machine in ../reduced/efa2779.tm does not halt from the two-sided all-zero tape. EFA1 is the binary-power first-order presentation fixed in ../evidence/theory-efa1.json and ../evidence/efa_search.py: classical first-order logic with equality, successor, addition, multiplication, binary power and order, the nine displayed arithmetic axioms, and every bounded-induction instance with parameters. Intermediate proof formulas are unrestricted.

There are 2,779 working states, 0 through 2778, initial control 0 and terminal label 2779. The initial head is at coordinate zero. Each of the 5,558 rows reads and writes one bit and moves exactly one cell left or right. The halt label is excluded from the working-state count.

The exact full-history encoding is on page 2 of ../release-volume/efa2779-complete.pdf. A t-step history contains all t+1 rows on [-t,t], a one-hot head marker and a 12-bit control per row. It checks every literal step. No macro, source-level, or accelerated history replaces it.

The complete manuscript is ../release-volume/efa2779-complete.tex and .pdf. It includes all 15 pages of the ordinary-calibration proof and all five pages of the physical reduction. Both source papers and the complete clause appendix are retained. The three SHA256SUMS.json files bind 125 original files. Linked inventories and findings remain in ../INVENTORY.md, ../FINDINGS.md, ../reduced/INVENTORY.md and ../reduced/RESEARCH_NOTES.md.

There is no conditional consistency premise in the equivalence. Neither consistency nor nonhalting separately is asserted to be provable in EFA. The proof uses explicitly bounded syntactic transformations and tape invariants, with elementary bounds verified by bounded induction. It does not apply a generic PRA-totality theorem inside EFA.

The release follows Protocol_A edition 2 at protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. Author and agent review are mathematical paper checks, not Lean verification. Full ordinary-Hilbert proof-printing software has not been implemented. This improves the direct baseline, without a minimality or world-record claim. No source repository or author is contacted or modified.
