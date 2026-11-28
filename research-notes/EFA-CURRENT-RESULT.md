# Current EFA results

The [1,732-state EFA paper](sefa-bb-determination-20261127/efa/README.md) gives the current direct construction and both equivalences inside EFA with its ordinary first-order proof predicate. The EFA303 separation below still applies to its frozen predicates.

## Earlier reports

27 November 2026, updated during the continuing two-agent EFA303 investigation.

The [1,867-state direct machine](../machines/efa1867/README.md) saves 20 states over EFA1887. The same ordinary EFA1 proof search and full written histories apply. A separate Python verifier checked both quotient maps on all 3,922 covered raw rows and rejected a changed write.

The [reviewed separation argument](efa303-separation-20261127/SEPARATION.md) resolves the earlier open converse for EFA303 negatively at paper level under standard EFA soundness. EFA proves ordinary Con(EFA) implies EFA303 nonhalting. It cannot prove the converse for the frozen predicates. The following table is retained as the historical checkpoint preceding that result.

## Earlier checkpoint

At this earlier checkpoint the smallest accepted direct machine was [EFA1887](../releases/efa1887-efa-v6.0.md). At independently reviewed paper-proof level, EFA1 proves ordinary Con(EFA1) if and only if the exact 1,887-state binary blank-tape machine has no full written halting history. The new table saves 35 states over EFA1922. All five isolated reproduction checks and the coordinator's separate Python projection check passed. No Lean certification or state minimality is claimed.

The unchanged 303-state candidate retains its earlier external ordinary-EFA1 calibration. The reverse ordinary-proof comparison is now accepted at independently reviewed paper level. Together with the accepted implementation theorem it gives EFA1 a proof that ordinary Con(EFA1) implies nonhalting of the exact 303-state machine. The converse remains open. Its status is:

| Connection | Current evidence |
|---|---|
| Raw-calculus refutation to full literal halting history, internally in EFA1 | Independently reviewed elementary paper bounds, including every earlier candidate, persistent store, spare cells and tape gap. |
| Full literal halting history to raw-calculus refutation, internally in EFA1 | Independently reviewed bounded extraction with explicit shadow-stack proof annotations. |
| Raw-calculus proof to the exact Equation DAG, and back | Concrete extraction and reinsertion with elementary bounds; finite coding and corruption checks reproduced. |
| Equation DAG to ordinary EFA1 proof | Complete independently reviewed informal syntactic printer: old-language bounded graphs, all nineteen rules, exact induction matrices and a fixed-height elementary output bound. |
| Unrestricted ordinary EFA1 refutation to raw-calculus refutation | Open. Needs an EFA-verifiable elementary proof transformation ending in an actual raw refutation. |
| Ordinary Con(EFA1) implies nonhalting of EFA303, internally in EFA1 | Established at independently reviewed paper level by the reverse printer and accepted raw/full-history comparison. |
| Nonhalting of EFA303 implies ordinary Con(EFA1), internally in EFA1 | Open. Requires unrestricted ordinary-refutation-to-raw-refutation transport. |

The [resource review](efa303-internal-20261127/independent/RESOURCE-REVIEW.md) removes the execution-bound concern at paper level. The earlier [reverse-transport checkpoint](efa303-internal-20261127/independent/REVERSE-ADVANCE.md) supplies raw Horn preprocessing and six ordinary equality families. The new [accepted reverse endpoint](efa303-progress-20261127/efa303-reverse-schemes-20261127/ENDPOINT.md) completes the previously missing schematic templates. Its [independent review](efa303-progress-20261127/coordinator/reverse-transport-review.json) checks graph totality, cross-radix sums, all nineteen rules, variable hygiene and the elementary proof-code bound. No refutation is invented as a test case.

The [forward-transport checkpoint](efa303-ordinary-transport-20261127/ATTEMPTS.md) exhibits short ordinary proofs whose numerical witnesses grow as variable-height exponentiation towers. This rules out a uniform numerical-evaluation shortcut. The witness terms remain short, so the example does not show that a symbolic refutation translator is impossible, or prove a lower bound for the desired translation.

The coordinator read both research notes and reproduced the forward and reverse finite checks in separate copies. The forward run checked 68 depths through 512 and rejected 18 corruptions. The reverse checks covered all nineteen schemas, raw/equation integer coding, six equality families and their negative controls. Every pinned input remained unchanged. These are partial research results and source-level mathematical arguments, not a completed EFA303 ordinary-consistency theorem.

Receipts: [forward reproduction](../evidence/efa303-forward-reproduction.json), [reverse reproduction](../evidence/efa303-reverse-reproduction.json). The original resource and author snapshots remain immutable. That bounded pass is historical. Two agents are now continuing the remaining forward logical translation problem. The complete reverse scheme is an informal proof, not a materialized full Hilbert bank or a Lean theorem.

The [atomic-DNE reduction](efa303-progress-20261127/efa303-functional-20261127/ATOMIC-DNE.md) removes non-atomic DNE with polynomial written-proof growth. The coordinator reproduced all 16 fixtures, the 1,495-row literal checker and seven corruption controls with every frozen byte preserved. This leaves unbounded cuts in place.

The [raw-growth argument](efa303-progress-20261127/efa303-functional-20261127/RAW-GROWTH.md) rules out a general elementary compiler preserving every finite-type EXP function as a raw description. It does not rule out a refutation-specific translator or prove that the requested EFA303 equivalence fails. All new files and review receipts are pinned in the [additive archive manifest](efa303-progress-20261127/ARCHIVE-MANIFEST.json).
