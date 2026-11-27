# nf-interp: New Foundations, NFU, Mac Lane set theory and the Axiom of Counting, in Lean

One package: the proofs on paper and the Lean code.

| Path | What it is |
|---|---|
| `paper.pdf` | The paper (159 pages). An overview of all results, then one chapter for each group of results, each statement with the name of its Lean theorem. Appendix A describes the Lean files and how to build and check them. |
| `paper/` | LaTeX source of the paper. `cd paper && pdflatex main` (three times). |
| `standalone/` | The Lean project that was built and checked: 149 files, 97,543 lines, no `sorry`. Lean 4.35.0, Mathlib, Foundation. |
| `*.lean`, `lakefile.toml` here | The same files in the layout that also uses con-nf (`con-nf.patch`). |
| `nfu-consistent/` | Four files: the consistency of NFU + Infinity alone. |
| `foundation-wrapper/` | The lakefile under which Foundation is built. |
| `check/` | Audit files and the outputs of `#print axioms`, `leanchecker` and nanoda. |
| `gen/` | Scripts that generated some of the Lean files and the audits. |

## Results

- `𝗡𝗙𝗨𝗜 ⋈ 𝗡𝗙`: NFU + Infinity and NF interpret each other. NF proves Infinity and refutes Choice.
- `𝗡𝗙`, `𝗡𝗙𝗨𝗜`, FunctionNF and CombNF interpret each other.
- `𝗡𝗙 ⊳ 𝗠`, `𝗡𝗙 ⊳ 𝗠𝗛`, `𝗠𝗛 ⊳ 𝗠𝗔𝗖`: NF interprets Mac Lane set theory with Choice. `Con(𝗠) ↔ Con(𝗡𝗙)`.
- `𝗡𝗙𝗨𝗜𝗖 ⋈ 𝗡𝗙𝗖`: the same with the Axiom of Counting on both sides.
- `𝗡𝗙𝗖 ⊳ 𝗭𝗖𝗥` and `Con(𝗡𝗙𝗖) ↔ Con(𝗭𝗖𝗥)`: NF + Counting interprets, and is equiconsistent with, Zermelo set theory with Choice and the rank axioms.
- On paper only (Chapter 18): `𝗭𝗖𝗥` does not interpret `𝗡𝗙𝗖`.

## Build

```bash
git clone https://github.com/FormalizedFormalLogic/Foundation.git
cd Foundation && git checkout fbcfee52cb4a892087fa978366282a9ebd844f29 && cd ..
cp -r nf-interp/foundation-wrapper . && cp -r Foundation/Foundation foundation-wrapper/
cd nf-interp/standalone && lake exe cache get && lake build
```

Last full build: 25 November 2026, 9,270 jobs, no errors. The details, and the layout with con-nf, are in Appendix A of the paper.
