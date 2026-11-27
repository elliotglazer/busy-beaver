# Exact presentation of the weak base

27 November 2026. This clarifies the finite-language wording in BOUNDARY.md and REVIEW.md. It does not change the target B = I-Delta0+Omega1 or the ordinary Q proof predicate.

## Language and axioms

Start with the pinned arithmetic-language I-Delta0+Omega1 and its pinned graph convention for Omega1. Add binary length, halving and smash through their unique arithmetic graphs. Their totality is supplied by Omega1 and bounded extraction. This is a conservative definitional expansion B# in the finite language {0,S,+,multiplication,order,halving,length,smash}.

Use the full bounded-induction scheme, not only the Sigma-b-1 polynomial-induction scheme. For each fixed formula and a proposed induction endpoint N, a fixed iterate of Omega1 bounds the values of every new-language term encountered below N. Replace function values by their bounded graphs using this common bound as a parameter, then apply the original bounded induction. This justifies the expanded induction instances without adding uniform exponentiation.

This conventional full theory is S2=T2, the union of the finite levels. It is not S1_2. Finite here means a finite signature. No assertion of finite axiomatizability of I-Delta0+Omega1 is made. The full induction scheme has polynomial-time recognizable instances.

The full IND scheme also proves the PIND instances of S1_2 by bounded strong induction. For a fixed bounded formula A, use the bounded invariant that A holds below the current endpoint; the case for half(x) is then available. These are uniform schematic proof conversions. Thus one can use the conventional presentation containing S1_2 required by the finite-consistency lower-bound theorem without replacing B by that weaker fragment.

The obstruction can be run in B# after lifting an assumed theorem of the original B. The required self-refutation comparison is the explicit B# theorem from Con(Q) to Con(S2). It is not inferred merely from external equiconsistency. The campaign's separately pinned feasible comparisons of ordinary formula and shared-line proof codes remain explicit dependencies.

## Parikh bounding

Buss's Theorem 1.2.7.1 assumes a bounded theory, not a finite list of axioms. An induction instance for a bounded formula can be expressed as the universal closure of a bounded matrix using a proposed endpoint. The paragraph immediately following that theorem gives this conversion. Every fixed term in the smash language has polynomial growth in bit length. The bounded existential history/refutation claims in this review therefore yield the stated polynomial bit bounds.

Source: Samuel R. Buss, First-Order Proof Theory of Arithmetic, Handbook of Proof Theory, 1998, Theorem 1.2.7.1, printed p.87, PDF page 9:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=9

The definitions of the language and full S2/T2 theories are in sections 1.3.1 and 1.3.3 of the same chapter. The internal comparison Con(Q) implies Con(S2), already over S1_2 and I-Delta0+Omega1, is in section 4.3.1, printed p.139, PDF page 61:
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61

## Finite consistency lower bound

Pudlak's class T consists of consistent finite-signature polynomial-time-axiomatized extensions of S1_2. The full bounded-induction presentation above fits that class. Theorem 3.1(1), the positive-power lower bound used here, has no finite-axiomatization assumption. Part 3.1(2) adds such an assumption for an upper bound; this review does not use that part.

Source: Pavel Pudlak, Incompleteness in the finite domain, revision 21 November 2017. The class is defined in sections 2.1-2.2, printed/PDF pp.5-6:
https://users.math.cas.cz/~pudlak/inco.pdf#page=5

Theorem 3.1(1) is on printed/PDF p.11:
https://users.math.cas.cz/~pudlak/inco.pdf#page=11

These sources were checked directly. Finite signature is not being conflated with finite axiomatization, and no finite axiom set for B is a premise of the reviewed exclusion.