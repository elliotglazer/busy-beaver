# EFA1867

Ordinary unrestricted Con(EFA1) is equivalent inside EFA1 to the absence of a full literal halting history of [this 1,867-state binary blank-tape machine](efa1867.tm). Table SHA-256: `bee6661dfadc300fdde48e8ca534277735fcceee27afd0a29f04e4723a7e996c`. The proof uses the same ordinary checker as EFA1887 and a different quotient of the same covered 2,341-state machine. This saves 20 states. [Complete manuscript](efa1867.pdf) and [TeX](efa1867.tex).

| Claim or finding | Evidence |
|---|---|
| E1. Ordinary syntax, both witness translations and full literal history bounds | The inherited proofs appended in the manuscript, from [EFA1887](../efa1887/) at commit 5413e0c30edece2eb91673e84f6aaaabf694c1d9, and the [coordinator's EFA1887 review](../../evidence/direct-theory-review-20261127/ROOT-EFA1887-REVIEW.md). |
| E2. Covered raw steps project with identical tape, head and time | [State map](efa1867-map.json), [independent Python row check](verify.py), [receipt](verification.json). 3,922 equations checked for each quotient; one corrupted action rejected. |
| E3. Arbitrary new full histories lift from blank | Bounded induction in the manuscript, reconstructed from the unique raw run. The map need not factor through the preceding quotient. |
| E4. Search | [Search code](search.mjs), deterministic 240-trial run; first 1867 at trial 168. Search uses the baseline mask, verification pins the independently regenerated one. |

Run these commands from this directory with Node and Python 3.10+. Supply an empty output directory for a fresh search. The essential check only needs the first two commands.

```text
node export-raw.mjs ../efa1887 raw.le32
python verify.py ../efa1887 raw.le32 efa1867.tm efa1867-map.json reproduction.json
node search.mjs ../efa1887 search-output 240
pdflatex -jobname=efa1867-transfer -interaction=nonstopmode -halt-on-error efa1867.tex
python assemble-pdf.py
```

The checks and mathematical transfer are by the author of the new quotient. The independently reviewed baseline supplies its source calibration and coverage. No Lean or independent mathematical review of the new transfer is claimed.

Release reproduction used Node 24.22.3 and Python 3.12.14. The complete PDF has 30 pages.
