# Z2364 inventory

| ID | Dependency and consumer | Evidence |
|---|---|---|
| Z2.1 | Ordinary proof predicate, the 46 Horn schemes and their typed codes imply bidirectional primitive recursive proof conversion. | Section on ordinary axioms, Horn induction and Appendix A of z2364.tex. Inherits Z9677 claims Z1–Z2 and their checked rule image. |
| Z2.2 | The fair bit-word enumerator accepts exactly a finite ground derivation. | Certificate reader section. Inherits Z9677 Z3, with the same 189 instructions, 14 stacks and 7,088 rule bits. |
| Z2.3 | A generic four-symbol stack operation realizes each push or three-way pop for arbitrary finite file lengths. | Shared interpreter section and suffix inductions. The original 9,677-state control specialization is replaced. |
| Z2.4 | The physical header binds each operation to its own proper return target. | 48,384 emission windows, 567 full dispatch windows, 704 graft equations, 1,696 complete binary wide cases, three corruption controls. check-glue.mjs and decoded-header-receipt.json. Uses Z2.3. |
| Z2.5 | Every transition from a valid blank computation is covered by the finite row set. | Uniform header/file invariant, 367 genuinely possible return cases, 960 local core windows, source-specific blank startup. partial.mjs and PARTIAL-PROOF.md. |
| Z2.6 | The 2,364-state literal realizes each covered step and accepts exactly when the raw search accepts. | check-partial.mjs independently parses the literal, checks every one of 4,760 projected actions, verifies one covered halt row, all classes and rejection of a mutated literal row. The proof handles arbitrary binary rows outside the coverage invariant. |
| Z2.7 | PRA proves the stated equivalence with literal rectangular histories. | Witness-map section composes Z2.1 through Z2.6, including positive step durations and conditional termination bounds for candidate enumeration; fixed rectangle syntax and header widths are explicit in the manuscript. |
| COMP | Theory source, transition compiler and certificate | Node v24.22.3, scripts and commands in REPRODUCE.md. Selected binary tables are fully expanded. All trial orderings and reported counts are in the JSON receipts. |
| REVIEW | Framework, independent review and publication controls | Protocol_A edition 2, 13 November 2026, elliotglazer/protocols revision 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. Framework supplies the archival standard. Root independently accepted the underlying Z9677 composition and read the fixed-program header argument. Final 2,364-state projection review is tracked independently by the coordinator. No kernel formalization claim. |

All mathematical premises concerning finite scans, syntax, integer coding and deterministic transitions are proved in the manuscript or follow by their explicit primitive recursive equations. Software verification is finite evidence, combined with the displayed unbounded induction. No published external theorem is used as a mathematical premise.
