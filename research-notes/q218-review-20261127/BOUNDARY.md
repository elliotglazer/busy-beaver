# The exact coverage requirement for a B-qualified Q machine

27 November 2026. B is I-Delta0+Omega1, used through its conservative expansion to the finite smash language with the full bounded-induction scheme. Finite refers to the language, not to a finite axiom set. This full theory is conventionally S2=T2, not S1_2. See B-PRESENTATION.md for the exact presentation and theorem hypotheses. Ref_G is ordinary unrestricted Q refutability in the pinned explicit formula/shared-line convention. M is one fixed deterministic binary machine on blank input. Its proposed history predicate is the ordinary bounded flat explicit predicate FlatH_M(D), with every accepting duration t(D) <= |D|.

## Necessary conditional polynomial time

If B proves

    (exists p Ref_G(p)) -> exists D FlatH_M(D),

then B also proves

    forall p exists D [not Ref_G(p) or FlatH_M(D)].

The matrix is bounded. Parikh's theorem gives a fixed term T(p) bounding D. Every fixed smash-language term has polynomial bit growth, so for a fixed standard polynomial P,

    B proves Ref_G(p) -> exists D [FlatH_M(D) and |D| <= P(|p|+2)].

Consequently the same B theorem bounds the machine's actual accepting duration by P(|p|+2). This is necessary for every proposed machine under this history convention. It is not specific to numeric proof enumeration or to 218 states.

This statement is conditional on the supplied p being an ordinary refutation. Under consistency it has no standard input. It is an internal theorem including nonstandard witnesses; replacing it by a statement only about standard finite proofs would lose the target.

Parikh provides an existence bound. It does not by itself provide a polynomial-time witness extractor from p. Conversely a PRA construction of a trace from p, or a B proof of its correctness when a huge capacity is supplied, does not establish the unconditional B existence theorem.

The reverse implication, if proved in B with bounded Ref_G, similarly yields an existential polynomial bit-length bound on some refutation in terms of |D|. A direct polynomial-size proof extractor is one sufficient way to discharge it, but is stronger than bare existential bounding.

## A sufficient constructive interface

A concrete phase-based implementation can satisfy the goal if the following are actually proved in B.

1. Its fixed deterministic blank program either halts earlier with a sound acceptance or completes all phases through m within (m+2)^a physical steps, for fixed a. The successful prefix up to that endpoint has a flat history of at most (m+2)^b bits, for fixed b. The proof must verify the actual loops, local transitions and data representation, and must not append transitions after a halt.
2. Every local acceptance yields an ordinary G-refutation, with a B-verifiable bounded construction or another proved existential comparison.
3. For some fixed c, every ordinary refutation p implies that at least one phase m <= (|p|+2)^c has a local acceptance.

Under these hypotheses the input p supplies enough smash capacity for the entire prefix through m, so B constructs an accepting literal history. Sound acceptance gives the other direction. A counted compiler and literal table still have to meet the 218-state requirement.

Condition 3 is the open coverage assertion. Conditions 1 and 2 do not imply it. A local proof verifier which accepts every ordinary proof, when that proof is supplied as input, is insufficient for a deterministic blank machine.

## Existential coverage versus preserving a witness

Condition 3 may find a refutation unrelated to p. It may solve for premise links, terms, substitutions or formulas within a generated bank. It does not require reproducing p, its padded variants or its exact erased skeleton.

A theorem asserting that every supplied skeleton appears by a polynomial phase is stronger. The fuel-blind descriptor driver fails that pointwise property: at most m distinct words are emitted through phase m, while polynomial-size padded proofs can carry more than m distinct premise-pointer words. This does not refute existential coverage of the contradiction.

An O(L)-bit descriptor for an arbitrary L-bit payload only bounds its numerical descriptor by 2^O(L). Enumerating all descriptors through that number gives an exponential phase, not condition 3. The distinction between descriptor bit length and its numerical index must remain explicit.

The sufficient assertion is a substantive conditional search theorem for the fixed conclusion False. Calling it a standard consequence of logical completeness or interpretation would leave a gap. It also must not silently be replaced by an assumption that general theorem proving is automatizable.

Conversely, establishing this one fixed-conclusion conditional assertion would not by itself prove general proof automatizability for variable conclusions. That would require a uniform reduction preserving the relevant proof and runtime bounds. No such reduction has been supplied here.

## What is and is not excluded

The reviewed arguments exclude particular interfaces:

- The original square-pair HFS history convention under the accepted ordinary comparison.
- The original P218 native packet completeness over B.
- The original literal Q218 with the reviewed flat extraction into P218.
- Existential replacement by polynomial-row refutations of polylogarithmic logical depth.
- Unary-register explicit-code architectures satisfying the low-depth extraction bounds described in REVIEW.md.

No reviewed argument excludes all fixed deterministic blank machines satisfying the current goal. Existence of any such machine remains unestablished in this campaign. No all-machine impossibility claim, no general state lower bound, and no assertion that the literature has an open problem of this exact formulation follows from this review.

