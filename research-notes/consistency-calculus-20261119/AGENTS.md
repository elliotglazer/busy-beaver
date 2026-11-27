# NF192-inspired consistency-machine research

User authorized ZF, PA and Q research in parallel and prioritizes informal verification over Lean. This is a new research campaign, not resumption of the old K214/EFA/PRA goal. On 2026-11-19 the user updated the active goal: ZF at most 206 states with ZF-provable equivalence to ordinary Con(ZF); PA at most 184 states with PA-provable equivalence to ordinary Con(PA); Q at most 183 states with B-provable equivalence to ordinary Con(Q), where B=I-Delta0+Omega1. Paper proofs are sufficient. Earlier PA191 and Q190 labels in archived reports are historical targets, not the current success criteria.

All previous research, synced sources, frozen Lean statements and published checkouts are read-only. Write only inside your assigned subdirectory here. Do not publish, contact authors, or edit automation settings.

Target: literal blank-start deterministic two-symbol machines, working-state count excluding halt, whose arithmetic halting statements are internally equivalent to ordinary classical first-order inconsistency of the named theory. Preserve the exact intended metatheory and coding. ZF now requires the comparison inside ZF, so a coded-model proof carried out in ZF is acceptable; PA-level uniform extraction is not an additional gate. PA requires PA internally. Q requires B internally; a stronger metatheory is not an accepted substitute. Report separately if that equivalence has not been established even for the starting baseline.

Focus on NF192-inspired calculus simplification and variable-free proof search. Mathematical obstructions and negative measured experiments are useful results. Do not replace the target by NF inconsistency, ground-only consistency, cut-free consistency, consistency on a cut, or a stronger-theory trivial nonhalting proof.

No Lean/Lake builds or remote compute. Small bounded local compiler, table, static proof-translation and simulation checks are authorized by the new request. Inspect code before executing it. Limit each optimization process to a bounded run, keep output/artifacts modest, and preserve sources and hashes for every candidate. No unbounded TM execution or bulk proof generation.

Separate: (1) mathematical comparison; (2) source calculus/search; (3) literal-machine simulation; (4) measured state count; (5) kernel verification. Count literal reachable transition states, not source DAG nodes. A candidate can have a measured count while its correctness remains open. No state-record claim without all conventional proof obligations closed and independently reviewed.

Each track produces a compact REPORT.md and receipt.json with tested proposals, exact assumptions, pins, commands, counts, successes/failures, and outstanding obligations. Root owns review and cross-checks. Workers may request an additional agent from root but must not autonomously spawn agents.
