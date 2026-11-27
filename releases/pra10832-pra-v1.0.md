# pra10832-pra-v1.0

The tagged commit containing this record freezes the complete 10,832-state PRA packet and the evidence for

\[
\mathrm{PRA}\vdash \neg\exists H\,\operatorname{FlatHalt}_M(H)
\leftrightarrow \operatorname{Con}(PRA).
\]

PRA is first-order primitive recursive arithmetic with all finite primitive-recursive function descriptions, defining equations, successor axioms, and parameterized quantifier-free induction.

These are paper results under [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with tracked author verification and an independent coordinator-agent source/mathematics review. They are not Lean certifications or minimality claims. Each machine is deterministic, has two symbols, starts in state 0 on a blank two-sided tape, and uses a separate halt label excluded from the state count.

The manuscript gives explicit syntactic proof translations, a complete ordinary first-order theory presentation, the exact certificate calculus, bounded search arguments, arbitrary-stack compiler invariants, and literal single-step rectangular tape histories. The original proof predicates allow arbitrary intermediate first-order formulas. No external consistency assumption is used to establish the equivalence.


## Binding and independent checks

The [machine packet](../machines/pra10832/README.md) contains the literal table, source generator, complete TeX/PDF, project scope, findings and claim inventory. Its original [MANIFEST.json](../machines/pra10832/MANIFEST.json) remains unchanged. The [import receipt](../evidence/direct-baseline-import.json) binds copied research and review artifacts. The supplemental [release manifest](../evidence/direct-release-manifest.json) also binds these release records and reproduction tools.

The literal table SHA-256 is `72896f59552bebbab3c4cd90fa29486cc29a1bf53bb88d8ab81f5982bf65a95f`. It has 21,664 rows, initial state 0 and halt label 10832. All working states are reachable in the transition graph; this does not claim that every state is visited from the blank tape.

The coordinator independently reviewed the full ordinary-proof/calculus/ROM/physical-table composition, reproduced the compiler and blank initialization from isolated inputs, parsed the literal tables with a separate Python checker, and ran malformed-table and compiler-mutation controls. The final publication packet was copied into a fresh directory and its essential commands rerun; [the recorded result](../evidence/pra10832-release-reproduction.json) reproduces every designated generated artifact byte-for-byte. Node v24.22.3 and Python 3.12.14 were used.

Final PDF review covered all 13 pages. For PRA, the final addition of PDF bookmarks preserved all page rasters from the visually reviewed version, as recorded by the author in the pinned PDF QA receipt. Z's final PDF was also independently rendered and visually checked. [The final binding review](../evidence/direct-theory-review-20261127/FINAL-ARTIFACT-REVIEW-v3.json) identifies the exact artifacts.

## Limits and retained findings

The finite examples supplement the arbitrary-input mathematical arguments; passing examples alone would not establish the theorem. No proof assistant was run for this endpoint. No claim of optimality, global championship, or independent human review is made.

The packet retains earlier larger implementations and unfavorable findings. The historical PRA243 candidate remains outside this theorem, with its still-open internal calibration obligations preserved. Q218's required B-internal theorem remains open and is unaffected by this release.

Repository visibility remains private. No upstream repository was modified.
