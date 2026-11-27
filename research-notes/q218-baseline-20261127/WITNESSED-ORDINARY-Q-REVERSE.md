# Witnessed ordinary-Q reverse translation

27 November 2026. Additive strengthening. This preserves all earlier frozen notes and their hashes. It adds a paper-existence result; the witness-extracted program, its full source proof and the complete numeric decoder bank have not been materialized.

## Result

There is a fixed polynomial-time function J such that, in the conservative function extension used to name this algorithm,

    B |- P_flatFour(X,1) -> Ref_G(Q,J(X)),

where B=I-Delta0+Omega1 and Ref_G(Q) is the unchanged ordinary unrestricted Q refutation predicate with shared proof lines.

The claimed strengthening is a supplied-proof translator, not a blank refutation finder. Its fixed polynomial degree and program size are not a small-machine state estimate.

The proof composes:
1. the existing explicit native-to-ordinary-B decoder;
2. a polynomial-time selector obtained from a consistency theorem in S1_2;
3. the existing B-verified ordinary-Q presentation transport.

No premise about uniform polynomial witness extraction from arbitrary theorems of full B is used.

## Primary inputs and exact source predicates

Samuel Buss, First-Order Proof Theory of Arithmetic, section2.1.1 uses finite-alphabet strings, binary variable indices and shared sequences of sequents. It defines ordinary proof validity by Delta-b-1 predicates in S1_2. Section4.3.1 states Con(Q)->Con(S2) already in S1_2. Theorem1.2.7.1 supplies Parikh bounds, and the sequent witnessing lemma in section3.2.2 supplies polynomial-time selectors at level1; uniqueness of a witness is unnecessary.

https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=36
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=9
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=50

Call these source predicates R_S(r) and R_Q(q). They mean ordinary refutations in Buss's full S2 and Q presentations. They are not bounded-formula consistency, a rank fragment or a cut-free predicate.

Here is the specific Delta-b-1 binding needed for full S2. Its induction-axiom test checks that a displayed formula is bounded and that the axiom has the induction pattern, with the appropriate variable conditions. Full S2/T2 ranges over all bounded formulas; recognizing this syntax requires no satisfaction test and no oracle for the truth of a bounded formula. Logical proof rows may have arbitrary quantifier complexity. A row checker parses literal formulas, validates an axiom or one unary/binary rule, and checks earlier-row references. Even if references are implicit in the source presentation, trying all earlier premise pairs remains polynomial in the explicit proof length. The source uses sequence proofs, not unfolded trees.

These are exactly the ordinary intensional proof predicates used in the cited consistency comparison. A nonstandard proof predicate with a semantic axiom oracle would not satisfy this binding and is not being substituted.

## Extract the selector in the source codings

Classically contrapose the cited S1_2 theorem:

    S1_2 |- R_S(r) -> exists q R_Q(q).

Introduce a dummy branch:

    S1_2 |- forall r exists q
      [ (not R_S(r) and q=0) or R_Q(q) ].             (A)

All predicates in the bracket are Delta-b-1. Use their bounded representatives. Parikh gives a fixed source-language term t(r) bounding q in (A). Its bit length is polynomial in |r|, because fixed smash-language terms have polynomial bit growth.

The bounded existential in (A) is Sigma-b-1. Apply the level1 sequent witnessing lemma and project the component witnessing q. There is a fixed FP function f, Sigma-b-1 definable in the usual conservative function extension of S1_2, such that

    S1_2 |- R_S(r) -> R_Q(f(r)).                     (B)

No uniqueness of Q refutations is assumed. The witness procedure is selected from one fixed standard proof of (A). Any proof normalization needed to obtain that procedure is performed on that fixed metatheorem, not on an incoming proof r. The runtime polynomial of f is therefore fixed, although this argument does not calculate a practical exponent or executable.

This is stronger than the earlier application of Parikh in full B, which supplied only an existential length bound. The stronger conclusion uses the separately cited S1_2 proof of the comparison and the level1 witnessing theorem.

## Compose the existing B-correct transports

Let K be the accepted explicit native-to-B decoder, h the ordinary B-presentation recoding into the source S2 proof format, and g the cut-preserving source-Q-sequent to campaign-G converter. Invalid inputs return a fixed dummy value.

The existing paper constructions give FP algorithms and B proofs of

    P_flatFour(X,1) -> Ref_B(K(X)),
    Ref_B(r)       -> R_S(h(r)),
    R_Q(q)         -> Ref_G(Q,g(q)).

The decoder deliberately chooses its fixed model bank in the agreed full-S2 presentation, so h is a syntactic recoding rather than an unproved arbitrary-theory translation. The output converter g preserves cuts and prior-row sharing. Its context projections, Boolean definitions, alpha-renaming, equality congruence and quantifier rules operate on explicit syntax with polynomial bounds. Neither converter unfolds a proof DAG or eliminates arbitrary cuts.

Set

    J(X) = g(f(h(K(X)))).

B contains S1_2 and therefore proves (B) in the same conservative function extension. It can combine that theorem with the already B-verified transports. Their correctness proofs do not themselves need to be upgraded to S1_2. Closure of FP under composition proves the stated complexity claim.

This composition uses the source predicates for the witnessing step; it does not silently apply witnessing to an arbitrary B proof of the transported theorem.

## Make the native decoder a total FP function

The direct reverse note eliminated a valid packet-width witness existentially. Here that choice can be made by polynomial search, using the exact physical layout of packed-native-proof-delta0.txt section3.

For any valid packet X:
- the positive stored width w gives base B0=2^w <= X, so w <= |X|;
- its last row has a positive tag, or is AX with head>=1, including Four's head10;
- hence its initial place p_last=2^{w(4+12(n-1))} is <=X;
- consequently the positive row count n is also <=|X|.

Scan widths w=4,...,|X|. Extract the four header fields; reject immediately if n is zero or greater than |X|, or if the recorded width/root fields fail. Check the n rows, earlier references, exact raw-pair constructor equations, padding and selected root0. Choose the first valid decoding with root conclusion1. If none exists, return the dummy value.

Nonunique widths are harmless: each accepted width describes an actual valid proof, and any valid width lies in the scanned range. The bounds do not rely on nonzero conclusion fields or on root0 being the last row.

For valid packets the top power W has at most13|X|+1 bits by the original last-row estimate. Even a rejected candidate with n,w<=|X| requires only polynomial-bit positions. New raw-pair graph values are polynomial-bit at each fixed-depth rule head and have the already reviewed unique bounded graph algorithms. Thus this scan is FP on every input. Its B proof uses the existing graph correctness and a bounded prefix invariant; it never scans the numerical witness box (X+1)^13.

The decoder then emits the ordinary B proof for that selected row list, reusing its fixed model bank and prior roots. This resolves the small choice issue without changing the native proof predicate.

## What this changes for search

For this particular flatFour certificate system, the return to ordinary Q is no longer only existential at the conventional paper level. A fixed polynomial supplied-proof translator exists, with B-correctness. The still-unmaterialized selector and proof bank prevent calling it an implemented executable.

In particular, a proposed blank search with a polynomial-time accepting-certificate replay into these native packets, or into the agreed ordinary B proofs, also has a polynomial-time ordinary-Q replay by composition. Such an architecture cannot claim to evade the ordinary-Q-finder issue solely by invoking the existential phrasing of the earlier reverse proof.

A genuinely different certificate interface might prove only in full B that acceptance implies the existence of a B refutation, without a feasible B-proof replay. This note gives no FP selector for that general interface. The scoped short-certificate exclusion in NONCONSTRUCTIVE-CALIBRATION.md remains valid even there, since its proof did not require an extractor.

The main missing obligation is unchanged: construct a fixed blank search whose conditional accepting phase is polynomial in the bit length of an arbitrary supplied ordinary Q refutation, provably in B. Neither J nor a supplied-proof normal form provides a p-independent search.

## Independent finite-fragment route

There is also a narrower way to obtain a polynomial Q printer for the finite fragment T used by K. Ferreira and Ferreira's Interpretability in Robinson's Q, Theorem3, supplies ordinary interpretability of I-Delta0+Omega_n in Q. Only its restriction to our fixed finite T is needed.

https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf#page=16

Choose the finite interpretation data and fixed ordinary-Q proofs of the interpreted T axioms, domain existence, equality and function obligations. Relativization must use each translated formula body once. Function interpretations can use fixed graph templates with explicit value variables. With a fixed finite bank and fixed interpretation dimension, proof translation preserves sharing and has polynomial size. If the interpretation has parameters, retain admissibility as an antecedent and discharge it using its fixed existence proof.

The main witnessed proof above avoids having to instantiate those interpretation packets. This alternative is not an asserted uniform polynomial translation of all S2 induction-axiom instances merely from the word interpretable.

## Pins and scope

Earlier native-to-B and ordinary-presentation paper source:
../q218-review-20261127/DIRECT-B-REVERSE-REPAIR.md
SHA256 ca5fa3c920ab9bf28fb990d2c8cfc1f0a53a7155805d0e94366a3c8075d97b1c.

Exact base presentation:
../q218-review-20261127/B-PRESENTATION.md
SHA256 531fa11897e6b8a61bce8f93c037435ab77b7b8ae3dc9ee0686de33db63a3372.

Earlier additive analysis:
NONCONSTRUCTIVE-CALIBRATION.md
SHA256 a8e352f93f9a6598081f3a781a9178c3a40868c2b98e9233b493d78a371a91ba.

This note strengthens the earlier existential-only status. It does not edit those historical files, assert that their original arguments already extracted f, or weaken the requested consistency/history notions. There is still no confirmed replacement binary Q machine or <=218-state count.
