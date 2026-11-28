# Q research status, 28 November 2026

For the [191-state pointed-adjunction machine](pointed-adjunction-20261128/machine-191.tm), the paper gives two EFA-provable implications with full blank-tape histories. An ordinary Q refutation implies a halt, and a halt implies an ordinary EFA refutation. These implications suffice for the numerical independence theorem in SEFA. Whether a halt implies an ordinary Q refutation in EFA remains open. [Proof and verification](bb191-independence-20261128/README.md)

The [75,239-state Q paper](sefa-bb-determination-20261127/q/README.md) gives the current nine-cell construction and its verification in B. The halting certificates are generic segmented diagrams. The conventional full-history claim in B remains open.

## Earlier reports

The new construction is a deterministic binary blank-tape machine with **105,611 working states**. Independent paper review accepts

    B proves Con_Ggamma(Q) iff there is no segmented halting diagram for this machine.

B is IΔ₀+Ω₁ in its conservative bounded-induction/smash presentation. Con_Ggamma(Q) is ordinary unrestricted syntactic consistency, with arbitrary quantified intermediate formulas and shared earlier proof rows. The exact table SHA256 is `7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590`.

The qualification about segmented histories is essential. The machine, blank tape and binary transitions are conventional. Its generic arithmetic halting predicate uses circuits that name complete physical rows and checks every actual transition and exact join. It agrees with ordinary halting in the standard natural numbers, and EFA proves the comparison with full written histories. The corresponding B equivalence with full histories is not established and fails for this dense enumerator under Cons(B). There is no new conventional full-history Busy Beaver independence theorem over B.

## Current result and evidence

The [source and phase proof](q218-baseline-20261127/Q-ORDINARY-SEARCH-PROOF-v1.md), [generic segmented theorem](q218-interface-20261127/SEGMENTED-CIRCUIT-HALTING.md), and [production binding](q218-interface-20261127/PRODUCTION-Q-SEGMENTED-BINDING.md) give the ordinary proof checker, complete binary implementation, exact canonical restart tapes and fixed polynomial local resource bounds. The [independent acceptance](q218-review-20261127/Q105611-INDEPENDENT-REVIEW.md) and [32-file snapshot](q218-review-20261127/Q105611-REVIEW-SNAPSHOT.json) bind their precise scope and bytes.

All 211,222 transitions were reconstructed independently. Root replayed the actual table through its first candidate rejection, 1,004,372,779 moves from blank, comparing the complete restored tape. A separate exact replay checked four rejections and binary carry through 6,342,414,455 moves. Finite tests support the implementation; the universal arithmetic equivalence rests on the reviewed paper proof. No Lean or serialized B proof is claimed.

The earlier results below remain useful research history. Their unmet full-history or small-machine targets must not be conflated with the new segmented-history theorem. In particular, this does not upgrade the historical Q218 table.

## Historical full-history search

The state ceiling was removed. No machine with the earlier B full-explicit-history equivalence was obtained. The [unary detector criterion](q218-interface-20261127/ANY-STATE-UNARY-DETECTOR.md), [independent review](q218-review-20261127/ANY-MACHINE-REVIEW.md), and [history audit](q218-review-20261127/HISTORY-ENCODING-AUDIT.md) retain ordinary Con(Q) and full explicit histories.

The new [strong-system consequence](q218-interface-20261127/STRONG-SYSTEM-CONSEQUENCE.md) gives a conditional obstruction under Pudlak's published strong-versus-weak proof-system conjecture. This is not an unconditional impossibility theorem. The [self-reference audit](q218-baseline-20261127/SELF-REFERENCE-SCHEDULE-AUDIT.md) and [Lob review](q218-review-20261127/SELF-REFERENCE-LOB-BOUNDARY.md) exclude dense enumeration of proofs of the machine's own nonhalting, subject to the stated ordinary consistency and coding assumptions.

A [binary-indexed construction](q218-interface-20261127/INDEXED-DETECTOR-AUDIT.md) and its [dyadic tally refinement](q218-interface-20261127/DYADIC-TALLY-CONSTRUCTION.md) give explicit conditional search designs. They require a particular deterministic solver with a capacity-relative correctness proof in B. Such a solver has not been supplied. Bare external complexity equalities do not discharge that requirement.

The [conditional-construction review snapshot](q218-review-20261127/CONDITIONAL-CONSTRUCTION-REVIEW-SNAPSHOT.json) pins the completed reviews. The later [whole-configuration beta note](q218-review-20261127/BETA-WHOLE-CONFIGURATION-BOUNDARY.md) has its own stated partial scope and does not replace the target history predicate.

The arithmetic arguments use ordinary explicit flat proof coding. The earlier field-list tests did not bind the outer single-integer serialization. The [Gamma comparison review](q218-review-20261127/GAMMA-COMPARISON-PEER-REVIEW.md) and current concrete G_gamma checker now supply that interface. General proof-system translations remain paper constructions unless a specific executable certificate is identified.

## Reviewed proof-calculus result

For the proposed predicate P_flatFour, the linked paper constructions establish both B-internal refutability implications:

- An ordinary G refutation of Q gives a P_flatFour proof of literal False. The [bounded forward scheduler](q218-baseline-20261127/BOUNDED-FORWARD-SCHEDULER-v2.md), [probe-label binding](q218-baseline-20261127/PROBE-LABEL-BOUND.md) and [independent review](q218-review-20261127/FORWARD-SCHEDULER-REVIEW.md) replace the old PRA-only resource argument. The fixed bank has constructive source recipes; its full numerical packets and complete emitter have not been produced.
- A P_flatFour proof of literal False gives an ordinary G refutation of Q. The [original direct reverse](q218-review-20261127/DIRECT-B-REVERSE-REPAIR.md) constructed an ordinary B refutation and used the internal consistency comparison existentially. The [witnessed strengthening](q218-baseline-20261127/WITNESSED-ORDINARY-Q-REVERSE.md) now establishes a fixed polynomial-time translator J with B-provable correctness, using the source S¹₂ consistency theorem and its witnessing theorem before composing the existing B-correct syntax transports. This is a paper existence theorem: its fixed source metaproof, executable selector and numerical proof bank have not been materialized. The [independent review](q218-review-20261127/CALIBRATION-AND-WITNESS-REVIEW.md) pins that scope.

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

## Further proof translation and quantifier coverage

The coordinator checked the primary Buss source for the witnessed reverse: the ordinary proof predicates in section 2.1.1, the S¹₂ consistency comparison in section 4.3.1, Parikh's theorem and the level-one sequent witnessing lemma in section 3.2.2. Witness extraction operates on one fixed metatheorem, not on a newly supplied proof. This strengthens the earlier existential-only report without giving an implemented blank search.

The [calibration review](q218-review-20261127/CALIBRATION-AND-WITNESS-REVIEW.md) also accepts a scoped obstruction to dense numerical enumeration: an overly short reverse certificate would contradict B's second-incompleteness theorem. It does not rule out all architectures.

Two independently reviewed [quantifier-coverage phases](q218-review-20261127/MODAL-UNPAID-REVIEW.md) have different hypotheses. Default-true unpaid universals remove the need to acquire GEN/V shells, while UI and mixed QK remain. A finite modal phase handles arbitrary GEN/QK, while genuine UI/V coverage remains. Both require a formula-closed paid domain and their stated Boolean resource bounds. Neither supplies a polynomial unary corpus for every refutation. The [principal-shell review](q218-review-20261127/PRINCIPAL-SHELLS-REVIEW.md) likewise verifies a supplied-domain construction, not automatic acquisition of that domain.

The additional immutable manifests are [calibration and principal shells](q218-review-20261127/CALIBRATION-PRINCIPAL-SNAPSHOT.json) and [modal coverage](q218-review-20261127/MODAL-UNPAID-SNAPSHOT.json). The earlier v6, clause, shallow and 48-file source snapshots are unchanged. Exploratory notes outside these exact reviewed sets retain work-in-progress status.

## Remaining separate targets

The earlier full-explicit-history equivalence over B remains open for other machines. The historical 218-state result remains a PRA paper result and does not meet that B criterion. The new 105,611-state machine solves the ordinary-consistency target with the explicitly stated segmented arithmetization; reducing its size is separate work.

Earlier conditional calculus branches still lack their own whole-refutation search bounds and some executable proof banks. Those are not assumptions of Q105611, which directly checks ordinary proofs.

[Findings and corrections in the earlier snapshot](Q-FINDINGS-20261127.md).
