# Findings after Z9677

F1 through F9 of the frozen ledger continue to apply to the unchanged ordinary proof search and file representation. The new reductions concern the physical realization of the same three-way stack machine.

| ID | Question | Version and resolution |
|---|---|---|
| F10 | Can scratch data left by a previous instruction or the loader affect a new branch? | Both header modes overwrite all eight scratch bits. check-glue.mjs enumerates the entire input header, checks the finite read boundary, and verifies the output and returned address. The guard E stops the arbitrary-size stack return scan. |
| F11 | The initial description allowed any finite JavaScript program despite machine-integer limits. | Following root review, header.mjs checks the finite instruction/target and signed 32-bit action bounds. The manuscript restricts the checked claim to its actual finite programs, records the 25-bit scratch limit and exact quotient-key condition. Unbounded mathematical tape data are handled separately by the proof. |
| F12 | Folding states after measuring representative programs could discard a necessary transition on another proof. | The marked rows are the union of complete bounded glue cases, the only possible boot, and exhaustive local file cases justified by the unbounded guard/stack invariant. Representative instruction fixtures play no role in proving that coverage. |
| F13 | Cross-phase merging or low-level defaults could produce a new blank-run halt. | The projected tape/head/control follows the covered equations literally. Each working image is a working control and there is one covered halt edge. Positive-duration backward simulation excludes a projected blank halt without a raw proof-search acceptance. |
| F14 | A partial quotient can trade count against greedy order. | Forward and reverse traversals gave 2,364 and 2,366 states. Independently checking the proposed map removes the heuristic from the claim of equivalence. |
| F15 | A corruption test should exercise the actual final table. | The independent checker flips a write in a retained projected row. The specific row equation fails. The synthetic accepting table retains a 54,079-step blank halt. |

The author checked the complete assembled argument, its 46 axiom and auxiliary rules, file protocol, code/mask interface and new 12-bit history field. The earlier Z9677 release remains separately tagged. The coordinator's additional review covers the ordinary-Z argument and the specified header integration, with exact follow-up scope recorded by the coordinator.
