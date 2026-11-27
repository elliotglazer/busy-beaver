# PA184

This directory contains the exact 184-working-state blank-tape binary machine and an independent reconstruction checker.

Run `node machines/pa184/verify.cjs` from the repository root. It verifies the pinned input hashes, reconstructs the table, checks all 6,776 decoder/return contracts and 3,810 contracted arithmetic edges, preserves the 58 engine rows, and reproduces the 44,181-step startup. It also checks that all 368 output rows are prescribed and all 184 working states are graph-reachable.

The source inputs are attributed to James Chang's BusyBeaver repository at the revision in `manifest.json`. They are inputs to the finite comparison, not a substitute for checking the ordinary-consistency interpretation.

The paper claim is that PA proves nonhalting equivalent to ordinary Con(PA). Its inherited PA196 forward proof translation is undergoing explicit dependency closure for Protocol A. The finite implementation verdict is complete; this initial archive is not yet a tagged Protocol A mathematical release and does not claim a new Lean verification.
