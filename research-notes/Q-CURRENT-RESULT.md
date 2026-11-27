# Q research status: 27 November 2026

This is an additive research snapshot, not a champion release. The target remains a blank-tape, two-symbol machine with at most 218 working states whose ordinary flat nonhalting statement is equivalent in B = IΔ₀+Ω₁ to ordinary Con(Q).

## Reviewed proof-calculus result

For the proposed predicate P_flatFour, the linked paper constructions establish both B-internal refutability implications:

- An ordinary G refutation of Q gives a P_flatFour proof of literal False. The [bounded forward scheduler](q218-baseline-20261127/BOUNDED-FORWARD-SCHEDULER-v2.md), [probe-label binding](q218-baseline-20261127/PROBE-LABEL-BOUND.md) and [independent review](q218-review-20261127/FORWARD-SCHEDULER-REVIEW.md) replace the old PRA-only resource argument. The fixed bank has constructive source recipes; its full numerical packets and complete emitter have not been produced.
- A P_flatFour proof of literal False gives existence of an ordinary G refutation of Q. The [new reverse construction](q218-review-20261127/DIRECT-B-REVERSE-REPAIR.md) and [root review](q218-review-20261127/ROOT-DIRECT-B-REVIEW.md) use an explicit ordinary B proof construction and the ordinary internal Con(Q)→Con(B) comparison. They do not supply a polynomial-time Q witness printer.

Thus these paper arguments compare ordinary Con(Q) with consistency of this new proof calculus in B. They do not prove that a blank machine finds a proof within the required resources. P_flatFour is not the native predicate of the old Q218 table.

The [result index](q218-baseline-20261127/CURRENT-RESULT.md) and [review manifest v6](q218-review-20261127/MANIFEST-v6.json) bind the accepted source versions. [Historical reverse correction](q218-review-20261127/HISTORICAL-REVERSE-CORRECTION.md) remains in force: the old decoder itself ended in an LK(U) refutation and did not establish the new B comparison.

## Search construction

The [live-interface construction](q218-interface-20261127/LIVE-INTERFACE.md) has a sound replay into the exact 49-clause Horn calculus. Small local interfaces now cover [arbitrary formulas with zero substitution](q218-interface-20261127/LOCAL-UI-AND-SCHEDULING.md) and [arbitrary explicit closed substitution terms](q218-interface-20261127/CLOSED-UI.md). The [independent review](q218-interface-20261127/independent-review/REVIEW.md) records the precise scope and tests.

The old formula-DAG expansion concern is addressed by the existing ordinary-Q game interpretation in [DAG-UI](consistency-calculus-20261119/q/astra62/DAG-UI.md); proof-row sharing alone would not suffice. Both root and the independent Q reviewer reread that specific argument. Its full executable ordinary proof printer remains unfinished.

A full proof must preserve identities across separate rows, especially MP. The build-once scheduling policy has an explicit family requiring linearly many live label records; local balancing alone cannot prove the required logarithmic bound. The [lexical normalization](q218-review-20261127/LEXICAL-NORMALIZATION-REVIEW.md) and [addressable theorem bank](q218-review-20261127/THEOREM-BANK-REVIEW.md) now have independent reviews within their stated scope. Normalization preserves ordinary proof endpoints. The bank supplies conditional capped-module saturation over a fixed acyclic dictionary. Neither result establishes whole-refutation search coverage.


## Further reviewed results

[Shallow UI normalization](q218-interface-20261127/SHALLOW-UI-NORMAL-FORM.md) now transforms every supplied ordinary Q proof in B with polynomial cost. It preserves each compacted line conclusion and literal False, while all instantiation annotations become zero, a variable, successor of a variable, or addition/multiplication of two variables. There are only quadratically many such annotations below the linear output-label bound. [The independent review](q218-review-20261127/SHALLOW-NORMALIZER-REVIEW.md) checks the proof and replays 105 legal cases and 24 rejection cases through both the current and historical ordinary proof verifiers. This removes arbitrary annotation acquisition; the new principal quantified formulas still require a uniform coverage argument.

[Clause elimination](q218-review-20261127/CLAUSE-ELIMINATION-REVIEW-v1.md) and [Horn-backdoor search](q218-review-20261127/HORN-BACKDOOR-REVIEW-v1.md) supply complementary polynomial phases when their explicit corpus and logarithmic resource hypotheses hold. The [stationary countermodel review](q218-review-20261127/ELIMINATION-MODELS-REVIEW.md) prevents earlier models from being reused after additional generalization seeds. These are conditional search results, not whole-refutation coverage.

Their immutable supplemental manifests are [clause review](q218-review-20261127/CLAUSE-REVIEW-SNAPSHOT.json) and [shallow normalization](q218-review-20261127/SHALLOW-REVIEW-SNAPSHOT.json). All earlier v6 files remain unchanged. Five additional checks were rerun successfully from this publication copy; [outputs and exact input hashes](../evidence/q-post-v6-checks.json) are retained. Newer unreviewed notes in the source archive retain their own qualifications.

## What remains

No B-qualified Q machine is certified. Remaining work includes the whole-refutation conditional search bound, a literal binary implementation and its state count, and numerical materialization of the proof emitters and banks. The historical 218-state result remains a PRA paper result and does not meet the present B criterion.

This snapshot preserves mathematical notes and reproducible finite checks. It does not claim a completed Protocol_A champion release. The separate PA184 Protocol_A release and its tag remain unchanged.

[Findings and corrections in this snapshot](Q-FINDINGS-20261127.md).
