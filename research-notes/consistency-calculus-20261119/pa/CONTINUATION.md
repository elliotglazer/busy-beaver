# PA191 target: second bounded construction packet

The requested 191-state target is not reached. This packet produces an actual 205-state equivalent-program table, a measured negative result, while retaining PA196 as the best calibrated baseline.

## Source optimization

The existing PA196 code has 3,812 primitive instructions and 182 distinct source DAG nodes. `reassociate_axioms.py` tried bounded grammar-sharing reassociations of four substantial logical-emitter regions. It completed 126 feasible trials; the best whole-source DAG had 191 nodes, worse than the baseline. This does not mean a 191-state machine was built.

`price_global_dp.py` optimized three complete primitive-word regions while preserving the exact primitive word and complete control-flow graph. The six-head region yielded 190 DAG nodes but an unacceptable eight-zero source run. The whole gate yielded 186 DAG nodes, depth 37 and zero-run six. The six heads plus gate yielded 191 DAG nodes, depth 48 and zero-run six. All retained inputs remain ordinary PA196's quantified calculus; no axiom or inference rule was weakened.

## Literal allocation and rejection of false reductions

The historical allocator's native-box-only protection filter produced a 169-state gate candidate and a 180-state full-emitter candidate. Both failed exact prefix binding at 3,810 source prefixes. Their numeric counts are counts of incorrect candidates, not consistency encodings. They were rejected.

`startup_protections.py` then protected all 58,154 original startup transitions, all rows outside the exact decoder region, and native arithmetic-box rows, totaling 237 of 392 rows. Neither source could be allocated without additional labels under these protections. Permitting 32 additional labels for the whole-gate source produced a reachable 205-state table with complete prefix binding.

The full existing symbolic runtime checker passed all 4,959 source primitive/branch cases for that table, including arbitrary valid natural-register contents and gap parameters. Maximum symbolic execution length was 506, and maximum extra gap one. All native arithmetic-box rows remain identical. Exact blank startup reaches the same canonical frame, head -2, after 58,154 steps.

`materialize205.py` independently checks that all 205 states are graph-reachable, emits the 410-row dense table with start zero and halt205, and records its exact native/dense binding. This table is in `dp-gate-startup-fresh32/candidate205.tm`. It is an actual measured table, not a source-node proxy, but it loses nine states against PA196.

## Mathematical preservation

Both successful source checks compare every primitive instruction and every normalized control-flow edge against the unchanged original PA196 source. The transformation only changes the binary source-tree layout. Therefore the proof-command calculus, formula codes, full PA induction interpretation, command selection and refutation compiler are unchanged. The changed physical table implements that same source with the checked startup and universal primitive simulations. A finite trace expansion/segmentation compiler preserves the ordinary PA-internal comparisons; no semantic assumption was added.

The conventional reverse ordinary-PA implication is documented separately in `INTERNAL-REVERSE.md`. Root subsequently accepted it at the paper-proof level relative to the pinned compiler contracts, after reviewing physical segmentation, the positive continuation invariant and command soundness; see `../review/pa196-internal-review.txt`. No new Lean or kernel claim is made here.

## Baseline hash reconciliation

Two read-only dense baseline copies have different newline encodings:

- `C:/Users/glaze/Documents/Codex/2026-11-12/bb-champions-audit/pa196/data/pa196.tm`: 5,002 bytes, LF only, SHA256 `e8bbccd4cfa325251ca95066db116b5aa766e404b0971c33c02772be1c3617a8`.
- `C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/bb196-lean-build/pa196/data/pa196.tm`: 5,394 bytes, 392 CRLF lines, SHA256 `0baa23fe55eeda89167889f960a049ea341813da9c242df08cb382fe3a3155d7`.

The original `baseline.py` checks the first copy and its exact agreement with the native Lean table. The second is not asserted byte-identical. Native input SHA256 remains `bd8d6561273cecd4468941ef99a5f0631bf2d229de5edd737a0722533cdb36c5`.

## NF-style calculus status

The concrete binder-free induction emitter remains 572 primitive instructions. A complete new predicate calculus still needs exact environment-pullback, quantifier instantiation/naturality, and typed or proved all-code semantics, with uniform proof translations in both directions. Generic Skolemization of all ordinary PA induction instances is a sound alternate approach at PA strength, but its complete schema-generation program has not been implemented. Removing those support operations would produce an uncalibrated smaller program and is not counted toward PA191.

The first-order head `exists d, E(h,d)` cannot currently be replaced by the much shorter `E(h,h)` on the strength of standard semantic equivalence alone. The current calculus has restricted quantifier axioms, and derivation of the old witness head from that replacement remains unproved. No such shortcut was emitted as a valid candidate.
