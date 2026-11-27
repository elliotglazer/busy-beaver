# Self-reference: constructive proof reduction and schedule audit

Date: 2026-11-27. Additive source review and construction test. This does not change the frozen ordinary-Q goal or any prior source file.

## Result and exact scope

The proposed dense search through ordinary Q or B proofs of its own literal nonhalting sentence cannot meet the required B calibration, assuming external Cons(B). The new reason is that the proposed calibration itself turns every found proof into an independently sound short inconsistency certificate. The argument does not exclude an arbitrary structured generator or an arbitrary machine.

This note independently checks SELF-REFERENCE-LOB-BOUNDARY.md in the reviewer folder, SHA256 2a1a729e49f4f8cf22d1c776550bedab2904ed95de46989cc983b86279447705. It gives a supplied-proof version of its ordinary Loeb step and tests some proposed schedule changes.

B means the agreed conservative presentation of I-Delta-0+Omega-1. All proof predicates are ordinary shared-line predicates. C_B means not Prov_B(False); C_Q means ordinary Con_G(Q). We retain the previously pinned B proof C_B iff C_Q. For a fixed deterministic binary blank machine M, FH_M(D) is the bounded explicit full-history predicate, H_M := exists D FH_M(D), and N_M := not H_M.

## The proof transformation uses no execution history

Assume, for a reductio, a fixed B proof of N_M iff C_Q. In particular fix a B proof K of N_M implies C_B.

Fix the usual Goedel sentence G for the ordinary B proof predicate. There are fixed S1_2 proofs, transportable into B, of

    G iff not Prov_B(G),
    C_B implies G.

These are the ordinary diagonal and second-incompleteness constructions. They are not a special slow provability predicate.

For any supplied ordinary A proof q of N_M, where A is Q or B:

1. Include q into B using the fixed feasible inclusion.
2. Append K and modus ponens to obtain a B proof s of C_B.
3. Append the fixed implication C_B implies G to obtain a B proof r of G.
4. Use the ordinary proof-checking introspection construction on the supplied r to obtain a B proof of Prov_B(G).
5. Append G implies not Prov_B(G) to r and obtain a B proof of not Prov_B(G).
6. Combine the two opposite statements in the ordinary proof calculus to obtain a B refutation.

The operation in step 4 verifies an explicit supplied proof. It is not a procedure that solves the theoremhood problem, and it is not an assertion of full arithmetical Sigma_1 completeness. The efficient binary numeral for r has length O(|r|).

Buss's ordinary arithmetization gives S1_2 proofs of the proof-introspection statements. Applying its Parikh bound and Sigma-bounded witnessing to the relevant supplied-proof statement also establishes existence of one fixed polynomial-time selector for step 4. Consequently the whole transformation has a fixed polynomial bitlength bound and B proves its correctness. We have not extracted or implemented that selector's numerical program. The exclusion below only needs existence of a bounded output, so it does not depend on this additional algorithmic strengthening.

The fixed proof K is present only under the hypothetical calibration. There is no claim that an arbitrary proof of a machine's nonhalting implies inconsistency without K.

Primary source: S. Buss, First-Order Proof Theory of Arithmetic, sections 2.1.2 and 2.1.3, printed pp.116-118, explicitly gives proof introspection and the ordinary Hilbert-Bernays-Loeb conditions for T extending S1_2. Sections 2.2.1 and 2.2.3, pp.119-122, give G and C_B implies G. Sections 1.2.7 and 3.2.2 supply the previously used bounding/witnessing interface.
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf

I read the relevant primary text directly in this pass. The Loeb principle may equivalently package the same reduction as Prov_B(C_B) implies Prov_B(False).

## Rechecking the dense-search exclusion

Suppose B proves that every accepting FH_M history of duration t supplies a q with

    Prf_A(q,N_M) and q <= (t+c)^d,

for fixed standard c,d. This is a numerical bound on the proof code, not a bound on its bitlength.

Under the hypothetical calibration, a supplied B refutation p gives some accepting full history. The agreed ordinary comparison and Parikh argument bound its duration by a fixed polynomial in n=|p|. The previous section gives a B refutation of bitlength at most a fixed polynomial in |q|. The displayed numerical bound makes this at most

    C (log(n+2)+1)^k.

For all sufficiently large n this is strictly below n. B proves the relevant elementary eventual inequality for the fixed C,k. Bounded minimization below p selects a least-length B refutation. External Cons(B) lets us discharge the finitely many standard codes below the fixed threshold by a finite B proof. The shortening then proves C_B in B, contrary to ordinary second incompleteness.

The proof may equivalently run in a model of B+not C_B. It does not use uniform existence of every long machine prefix, any full Sigma_1 completeness principle, or an efficient selector for the accepting history. It needs only the bounded full-history calibration and the stated accepted-proof code bound.

This independently validates the reviewer note's main exclusion. The result is conditional on external Cons(B), not an unconditional general machine impossibility theorem.

## What schedule changes do and do not fix

Dense numerical enumeration, lexicographic enumeration of explicit proof bitstrings, and their fixed-polynomial rank distortions satisfy the small-code hypothesis when the relevant rank-versus-time invariant is proved for the machine. They therefore fail under the required calibration.

Merely inserting dummy lines, repeating subproofs, or wrapping a candidate with an effectively erasable padding layer does not fix this. More precisely, suppose the accepting run supplies a core code c <= poly(t), and B proves that a fixed polynomial-time expansion E on the bitstring c produces a valid proof E(c) of N_M. Its output bitlength is polynomial in |c|, hence polynomial in log(t+2). Applying the transformation above to E(c) restores the same short-refutation contradiction. Erasing the padding can give the same conclusion if it recovers such a small core proof.

The expansion restriction is essential. A numerical scheduling index c can select a proof with order t explicit bits by a computation lasting order t. Such an expansion need not be polynomial in |c|. Its full output or its verifying execution may be required to justify acceptance. No independent bounded small certificate follows from the mere existence of the short index.

Likewise, a structured generator might produce a long useful proof early without enumerating every shorter bitstring. Candidate counting alone cannot refute it: the target requires finding some inconsistency witness when one exists, not listing all proofs. I have not established the necessary deterministic coverage theorem for such a generator, and the dense-search exclusion must not be applied to it without a proved small-core invariant.

A syntactic paradox trigger whose local acceptance already entails Prov_B(N_M), with a polynomial-bit supplied derivation from a small code, falls under the same reduction. An arbitrary self-referential Boolean trigger with no such local implication does not. Its correctness and coverage remain separate mathematical obligations.

## Construction status

No new machine or transition table was produced. Feasible diagonalization and ordinary explosion can construct short related proofs from a supplied refutation, but they do not tell the blank deterministic search where those proofs occur. The new result removes dense own-nonhalting proof search, including the stated padding variants, from the candidate list. It leaves structured long-output generators and the separate root-certificate direction unclassified.

The earlier PRIMARY-LITERATURE-AND-FINITE-CERTIFICATES.md, SHA256 7f44caa3bb451dd3d35d35c8ef56bdf40ad24650aeee587a050d56566103c2a2, correctly said that an independent short certificate did not follow from the execution-based reverse alone. This additive argument supplies it only after hypothesizing the requested calibration. No prior file is superseded in its unconditional scope.
