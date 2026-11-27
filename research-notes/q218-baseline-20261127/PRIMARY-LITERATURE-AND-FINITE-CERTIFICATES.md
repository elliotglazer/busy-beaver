# Primary-source search and a finite-consistency certificate test

Date: 2026-11-27. Additive research note; no frozen result is changed.

## Exact target and status

Let B = IDelta0 + Omega1, with the same ordinary shared-line proof predicates and explicit literal binary TM histories fixed in B-PRESENTATION.md and MACHINE-ENCODING-AUDIT-v2.md. The target is a fixed deterministic blank-input machine M for which B proves

    (exists D FlatHalt_M(D)) <-> (exists p Ref_G(Q,p)).

There is no state cap. This source search did not find a theorem furnishing this exact construction, and it did not find a general impossibility theorem. This is a report of the sources checked, not a claim that the problem is known open or that the literature contains no answer.

## 1. Sources checked and their actual interfaces

### Buss: computation predicates and feasible functions

Source: Samuel Buss, First-Order Proof Theory of Arithmetic,
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

Relevant anchors are 1.2.7 and Theorem 1.2.7.1 (printed p.87), the explicit sequence coding in 1.2.8(m)-(o) (printed pp.92-94), and the feasible-function discussion in 1.3.4 (printed pp.103-104).

The computation predicate takes an already supplied computation code. Feasible total-function representation supports polynomial-time syntax checking and construction. Neither operation is an unconditional conversion of an arbitrary existentially supplied refutation into the complete history of a deterministic blank exhaustive search. Our Parikh runtime restriction concerns the latter conditional existence assertion.

The exact sequence-coding audit is already in MACHINE-ENCODING-AUDIT-v2.md; classical CRT beta codes must not be substituted for Buss's explicit delimiter coding without a separate conversion proof.

### Ferreira and Ferreira: a universal NP predicate

Source: Fernando Ferreira and Gilda Ferreira, Interpretability in Robinson's Q,
https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf
Section 5, Proposition 6, printed pp.14-15; Section 4, Proposition 4, printed p.13.

They define a feasible predicate C(u,x,y,z) for a supplied terminating deterministic computation, then D(u,x,z)=C(u,x,0,z). For each fixed Sigma-b-1 formula phi(x), their representation has the shape

    phi(x) <-> exists w,z <= 2^((|x|+2)^e) D(e,<x,w>,z)

in S1_2. The variable w remains a guessed witness. The universal predicate has a separately supplied size bound.

Applied to an ordinary polynomial-time refutation verifier, this pays checking a supplied candidate or a nondeterministic accepting branch. It does not remove the guess or yield a deterministic blank search with polynomial acceptance time in the bitlength of an arbitrary existing refutation. The same paper's interpretation of B in Q does not state that search conversion.

### Carbone: witness-comparison fixed points

Source: Alessandra Carbone, Provable Fixed Points in IDelta0+Omega1,
revised July 1990 preprint, X-1990-11,
https://eprints.illc.uva.nl/id/eprint/589/1/X-1990-11.text.pdf
Published version: Notre Dame Journal of Formal Logic 32(4), 1991, 562-572,
https://doi.org/10.1305/ndjfl/1093635928

Read directly: preprint introduction pp.1-3, definitions pp.4-5, and Theorem 3.1 with nearby lemmas pp.6-8. The paper concerns modal witness-comparison formulas with only provable fixed points. Its weak replacement for general Sigma1 completeness is Visser's principle

    Prov_B(C(S) -> s) -> Prov_B(s),

where S is a finite family of Sigma1 sentences, C(S) conjoins their completeness implications, and s is Sigma1. The introduction explicitly distinguishes this from assuming all ordinary Sigma1 completeness in B.

The desired implication (exists p Ref_Q(p)) -> (exists D FlatHalt_M(D)) is a Boolean combination of Sigma1 sentences, not an application with a Sigma1 conclusion of the displayed form. A fixed point identifying a formula or program does not supply its search history. No extraction of the target from Carbone's theorem has been established here.

The downloaded preprint and page images are reading copies, not part of a proof certificate.

### Pudlak: feasible finite-consistency proofs

Source: Pavel Pudlak, Reflection principles, propositional proof systems, and theories, arXiv:2007.14835v1,
https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf
Section 4.3, Theorem 4.8, printed p.23 (PDF page index 22).

For finitely axiomatized sequential T, the theorem gives polynomial-time generated T-proofs D_n of finite consistency Con_T(n). It explicitly also gives S1_2-provable correctness of the generated proof codes. This is stronger than merely an external algorithm producing valid proofs. The theorem proves syntactic validity, not uniform truth reflection for their conclusions.

It therefore does not by itself furnish a machine that detects a nonstandard refutation. The concrete failed conversion is analyzed next.

## 2. Concrete root-only attempt: check generated finite-consistency proofs

Take a fixed finite sequential presentation T of S1_2. Its finite axiomatizability is established in Ferreira-Ferreira Section 5, Corollary 1. Use ordinary proofs and the accepted feasible presentation transports; no restricted Herbrand or cut-free consistency is introduced.

Write FC_T(n) for the absence of an ordinary T refutation with at most n bits. Let F(1^n) be Pudlak's polynomial-time generator. Its syntactic correctness gives, in B, the length-parameter form

    forall x Prf_T(F(1^|x|), code(FC_T(|x|))).

Unary input is written here to keep the resource bound explicit: the algorithm runs in polynomial time in n, not log n. B can form its polynomial-size run from x because n=|x|. This does not require Exp.

Candidate M_F:
  for n=0,1,2,...,
  compute F(1^n);
  check that it is an ordinary T proof of FC_T(n);
  halt if the check fails.

This candidate does not solve the target. The uniform syntactic theorem already proves that no literal halting history of M_F exists. For a purported halting history, the stage counter and its actual generated packet are available; the polynomial generator's unique output and correctness refute the alleged failed check. No assertion that every arbitrarily long prefix exists is used.

One cannot replace the syntax check by truth of its conclusion at no cost. Suppose C(n,c) were a B-sound root-only certificate predicate:

    B proves C(|x|,c) -> FC_T(|x|).

If a B-provably total conversion of F's output into c also had B-provable successful verification for every x, B would prove forall x FC_T(|x|). Taking x to be any alleged ordinary refutation code proves Con(T).

Our already fixed ordinary comparison implies, for this T,

    B proves Con(T) <-> Con(Q) <-> Con(B).

The first equivalence uses Q inclusion in T for one direction and the accepted B theorem Con(Q)->Con(S2) for the other. Thus the proposed uniform truth conversion would make B prove its ordinary consistency, contradicting ordinary Godel II under the external assumption Cons(B).

Scope:
- This excludes the above B-verified syntax-to-truth conversion, not all root-only certificate generators.
- An external polynomial-time generator whose successful verification is only provable from Con(Q) is not excluded by this argument. Constructing one remains an actual missing step.
- A proof code of FC_T(n), a propositional/semantic certificate of FC_T(n), and the truth of FC_T(n) are three different interfaces.
- The argument does not assume or establish that all finite-consistency tautologies require long propositional proofs.

## 3. A self-reference route left open, not silently excluded

A possible different design lets M search for an ordinary Q proof of its own explicit nonhalting sentence s_M, and halt when it finds one. Its program and sentence require a paid effective fixed-point construction; no numerical machine has been emitted here.

There is a potential reverse argument using BOTH the discovered proof of s_M and the full literal halting history, which supports a Q proof of the opposing Sigma1 assertion. This is different from a locally sound short certificate c whose validity alone implies Q inconsistency.

Therefore the existing independent-local-certificate compression obstruction cannot simply be cited against every such self-referential design. The implication

    Prf_Q(q,s_M) -> exists p Ref_Q(p)

is not supplied merely by the intended behavior of M: deriving it would already require proving that M reaches q or another accepted proof.

The forward problem remains unchanged and unpaid: ordinary explosion turns a supplied Q refutation into a Q proof of s_M of polynomially comparable bitlength, but numerical enumeration of such proofs can take exponential time in that bitlength. No theorem checked here yields a small enough first proof of s_M, or otherwise gives B the complete short accepting history. The fixed-point literature above does not provide that quantitative step.

This is a scoped distinction and an uncompleted candidate, not a positive machine result.

## 4. Result of this pass

The useful source finding is the explicit witness retained in feasible universality and the stronger-than-external syntactic guarantee in Pudlak's finite-consistency generator. The concrete finite-proof-checking detector fails for a proved reason. There is still no B-calibrated deterministic blank machine with explicit histories, and no general no-machine theorem has been claimed.
