# PA184 PRA release 3.0

This release provides a complete paper proof for the same 184-working-state, two-symbol, blank-tape machine:

\[
\mathrm{PRA}\vdash \neg\mathrm{Halt}(M_{184})\;\longleftrightarrow\;\mathrm{Con}(\mathrm{PA}).
\]

The right side is ordinary syntactic consistency for the pinned Foundation Peano provability predicate, including full induction with parameters. The left side uses literal deterministic tape histories from state 0 on the blank tape; state 184 halts. No consistency or soundness assumption is a premise of the equivalence.

Status: **Protocol_A tracked author verification**, under [Protocol A edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with independent agent review and the recorded finite checks. This is a paper result, not a Lean-verified theorem.

- [Complete 45-page PDF](../research-notes/pa184-20261127/protocol-a-3.0/pa184-pra.pdf)
- [Complete TeX](../research-notes/pa184-20261127/protocol-a-3.0/pa184-pra.tex)
- [Exact target and scope](../research-notes/pa184-20261127/protocol-a-3.0/PROJECT.md)
- [Inventory and applications](../research-notes/pa184-20261127/protocol-a-3.0/INVENTORY.md)
- [Findings and corrections](../research-notes/pa184-20261127/protocol-a-3.0/FINDINGS.md)
- [Independent mathematical/source review](../research-notes/pa184-20261127/independent-review-v3/REVIEW.md)
- [Final assembly/PDF check](../research-notes/pa184-20261127/independent-review-v3/final-release-qa.json)
- [Transition table and implementation checker](../machines/pa184/README.md)

| Artifact | SHA-256 |
|---|---|
| Canonical machine | 8dde96bc9027696f2cbad65bdc39ac8212951c1e22ea555603c8afbd8067b197 |
| Final TeX | e9a34167822e483b654d4e9a9f955456a9d47817ae5319e3fe66cb993a753383 |
| Final PDF | 67a13ca6fae29a534a16541038796ca5937266d943f5bb94ebec495db53a62e2 |

Tag: `pa184-pra-v3.0`.

The paper proves the all-value register contracts, ordinary-to-native and native-to-ordinary proof transformations, exact bounded-exponential/HFS/syntax/proof graph comparisons, and PRA correctness using bounded Boolean invariants. These discharge the conditions in [version 1.0](pa184-conditional-v1.0.md). Earlier candidate and conditional records remain unchanged.

Checks include 368 table rows, 6,776 window contracts, 3,810 contracted edges, the 44,181-step startup, all 3,812 source instructions, 264 symbolic register operations, 57 logical schemata and targeted exponent/induction-closure controls. Mutation controls are recorded. The finite tests support the general paper arguments; they do not replace them.

Reproduction commands and pinned inputs are in the inventory. Build the paper with Tectonic or a current LaTeX installation including xurl. The final PDF was rendered and visually checked. Q218 retains its separate B = IΔ₀ + Ω₁ target, which remains open.
