# EFA303 internal-calibration research checkpoint

This is additive work on the exact 303-state EFA machine. No published table, source, earlier paper, or release repository was changed. The complete ordinary-EFA1 internal equivalence remains open.

## New result offered for independent review

RESOURCE-BOUND.md gives explicit elementary upper bounds for the entire literal run forced by a supplied raw-calculus refutation. The bound includes every preceding scheduler candidate, all carried stack values, all appended physical spares and the growing gap. It also gives bounded reverse extraction from a literal halting history to a raw proof. This is a conventional mathematical argument with source checks, not a Lean certificate or a statement that ordinary Con(EFA1) has already been internally calibrated.

PREDICATES.md specifies explicit flat ordinary and raw proof codes and the full written-history codec. LOGICAL-BOUNDARY.md separates the still-missing ordinary-to-raw elementary proof transport from the reverse ordinary proof-template library. It explains the role of Parikh boundedness and the precise limits of the Q segmented-history transfer.

## Reproduction

From this directory, with Python 3:

    python resource_audit.py

The script verifies every input hash in INPUTS.json, resolves all 6513 source sites, checks all 8278 runtime records, binds the 1031 emitter macros, runs 1080 supplementary small-input examples, executes two complete candidate4 commands, and replays every one of the 128704 literal startup steps from blank tape. The checked final tape is compared in the correct head-relative frame coordinates. It writes resource-audit.json with the exact checker and resource-proof hashes.

The finite examples are not extrapolated into a universal theorem. The all-input polynomial macro bounds and their elementary iterations are stated and argued in RESOURCE-BOUND.md; those are the principal mathematical review obligations.

## Exact input provenance

inputs/machine.tm and the native table/startup/artifact copies come from the frozen EFA303 baseline under efa-champion-20261127/baseline. The raw source, conventional compiler/runtime/scheduler/theory proofs and prior transport proposal were copied into this checkpoint and are pinned in INPUTS.json. Meaning.lean was read from the historical champion tree and copied only after its exact SHA256 matched 7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe. The nine-axiom theory data came from the frozen direct-EFA baseline's evidence directory. The Q introduction and segmented-history note are references only.

The old copied source documents retain their historical pending-review labels. Later accepted conventional reviews are recorded by their existing consumers; this checkpoint does not rewrite that history or turn those conventional results into kernel-checked ones.

## Findings retained

1. Raw EXP/SUM descriptions are manipulated as numerical syntax; the source never evaluates arbitrary-depth described functions.
2. Each complete source command has a fixed polynomial majorant in the entire incoming state. Iterating a fixed power over the finite candidate interval gives a fixed-height exponential, despite retention of the store.
3. The physical spares and gap are at most linear in the primitive source clock; the exact runtime vectors convert that clock to an elementary literal bound.
4. The Q reset contract does not transfer. Candidate4 preserves different incoming stack values. This does not obstruct the direct bound.
5. EFA's ability to flatten a supplied segmented history cannot supply the missing ordinary-to-raw proof transformation.
6. Any EFA proof of the ordinary-to-raw refutation implication entails an elementary witness bound by Parikh boundedness. No such bound or impossibility theorem for the exact calculus has yet been established.
7. The reverse graph-definition strategy still requires an actual finite ordinary proof-template library. No status table should omit this separate remaining obligation.

## Development corrections

The new startup replay initially compared absolute tape coordinates directly with a receipt explicitly storing head-relative coordinates. Its diagnostic showed a uniform shift of -2, the recorded final head. The assertion was corrected to compare actual_coordinate - head, consistent with the documented F64 frame. This was a checker-origin mistake; no source, startup receipt or table was changed. The completed replay checks the entire set of one-cells.

The resource proof was tightened before this checkpoint to state explicit proof coding, shadow-stack handling of pair(0,0)=0, and a bounded finite call-table argument instead of induction over an unbounded all-stores assertion.

## Status

Author-level execution-bound proof: supplied, awaiting independent review.
Ordinary EFA1 internal equivalence for EFA303: unresolved.
Machine count: unchanged, 303 working states.
Git/publication actions: none.
