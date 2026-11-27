# PA184

This directory contains the exact 184-working-state blank-tape binary machine and an independent reconstruction checker.

Run `node machines/pa184/verify.cjs` from the repository root. It verifies the pinned input hashes, reconstructs the table, checks all 6,776 decoder/return contracts and 3,810 contracted arithmetic edges, preserves the 58 engine rows, and reproduces the 44,181-step startup. All 368 output rows are prescribed and all 184 working states are graph-reachable.

The source inputs are attributed to James Chang's BusyBeaver repository at the revision in `manifest.json`. They determine the finite construction.

The [version 1.0 release](../../releases/pa184-conditional-v1.0.md) includes a complete [TeX manuscript](../../research-notes/pa184/construction/protocol-a/pa184.tex) and [PDF](../../research-notes/pa184/construction/protocol-a/pa184.pdf), source inventory, findings and reproducible computations. Ordinary Con(PA) equivalence is conditional on K and P in that version. The metatheory stated there is PA. PRA is the accepted target for subsequent work, not an established lowering of this proof.

Later papers are archived as working follow-ups. They do not strengthen the frozen version 1.0 claim. No new Lean verification is claimed.
