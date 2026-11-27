# PA184

This directory contains the exact 184-working-state blank-tape binary machine and an independent reconstruction checker.

Run `node machines/pa184/verify.cjs` from the repository root. It verifies the pinned input hashes, reconstructs the table, checks all 6,776 decoder/return contracts and 3,810 contracted arithmetic edges, preserves the 58 engine rows, and reproduces the 44,181-step startup. All 368 output rows are prescribed and all 184 working states are graph-reachable.

The source inputs are attributed to James Chang's BusyBeaver repository at the revision in `manifest.json`. They determine the finite construction.

## Historical version 1.0

The [version 1.0 release](../../releases/pa184-conditional-v1.0.md) includes a complete [TeX manuscript](../../research-notes/pa184/construction/protocol-a/pa184.tex) and [PDF](../../research-notes/pa184/construction/protocol-a/pa184.pdf), source inventory, findings and reproducible computations. Ordinary Con(PA) equivalence is conditional on K and P in that version. The metatheory stated there is PA. PRA is the accepted target for subsequent work, not an established lowering of this proof.

Later papers are archived as working follow-ups. They do not strengthen the frozen version 1.0 claim. No new Lean verification is claimed.

## Version 3.0 — current paper result

The [PRA release](../../releases/pa184-pra-v3.0.md) supplies a complete 45-page [paper](../../research-notes/pa184-20261127/protocol-a-3.0/pa184-pra.pdf) proving, in PRA, that this exact machine does not halt iff ordinary PA is consistent. It includes the formerly conditional register and proof-translation arguments, the original Foundation provability-formula bridge, and quantifier-free verification of the witness transformations. The [ledger](../../research-notes/pa184-20261127/protocol-a-3.0/FINDINGS.md) and [independent review](../../research-notes/pa184-20261127/independent-review-v3/REVIEW.md) specify the checks and historical corrections. Status: **Protocol_A tracked author verification**, with independent agent review. The machine bytes are unchanged; no Lean certification is claimed.
