# Supporting proofs

Resolve all paths beginning with `ZF/` or `ZF-160/` under `predecessor/`. The original hashes in [IMPORTS.md](IMPORTS.md) identify the research sources. The table below gives the corresponding distributed files. The five edited notes have updated references and packaging. Their contents require mathematical review.

| Earlier input | Distributed path | Comparison |
|---|---|---|
| Ordinary rows | `ZF/ordinary/src/ZSetOrdinary.lean` | Exact |
| Ordinary numerical converse | `ZF/ordinary/src/ZSetReverse.lean` | Exact |
| Ordinary comparison argument | `ZF/ordinary/PROOF.md` | Edited note |
| Proof-coding audit | `ZF/ordinary/review/REPORT.md` | Edited note |
| Register proof and expansion | `ZF-160/physical/REPORT.md` | Edited note |
| Command proof and forcing lemma | `ZF-160/lean/SCmd.lean` | Exact |
| Biased decoder, packing and growth | `ZF-160/lean/SSerial.lean` | Exact |
| Raw formulas | `ZF-160/lean/CRaw.lean` | Exact |
| Word evaluation and spelling | `ZF-160/lean/CWord.lean` | Exact |
| Protected-copy proof | `ZF-160/logic/SINGLE-PAIR.md` | Edited note |
| Logical audit | `ZF-160/logic/REPORT.md` | Edited note |
| Reverse translation and command equivalence | `ZF-160/lean/Return.lean` | Exact |
| Earlier command proof source inventory | `source-map.tsv` | Rebuilt index |
| Additional calculus module | `ZF-160/lean/Cryptids/Zf173/CGB2Calc.lean` | Exact |
| Additional isomorphism module | `ZF-160/lean/Cryptids/Zf173/CGB2Iso.lean` | Exact |

The [source map](source-map.tsv) covers the 257 entries of the earlier command inventory. In the earlier edition 207 files match byte for byte and 49 contain the full original bytes with material prepended. The remaining file in that edition, TreeData.lean, differs only by a notice and consistent renaming of an identifier prefix, verified by direct comparison. This comparison does not recompile the proof.

The last column gives the hash in this exact proposal. [TickStartup](predecessor/ZF/machine/proof/lean/TickStartup.lean) includes a new attribution notice for the adapted [Cryptids arithmetic proof](https://github.com/google-deepmind/cryptids/blob/7089d0339824ea5ef3df38819ebb4bf93b18fb56/Cryptids/Zf173/Core/CProofArith.lean). See [formatting changes](predecessor/WHITESPACE.md) for the exceptions to exact reproduction of the earlier distributed code. [Acknowledgements and licenses](predecessor/ZF/machine/proof/CREDITS.md) identify the upstream dependencies. The older files are included for inspection of individual mathematical arguments. Historical commands, build trees, comparisons and run reports refer to their original editions. The finite check for this submission needs no Lean environment. No new certified end theorem is claimed.
