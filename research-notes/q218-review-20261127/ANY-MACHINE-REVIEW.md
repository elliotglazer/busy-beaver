# Any-state ordinary-Q machines: independent scope review

27 November 2026. This additive note preserves all earlier snapshots. The state ceiling is removed. The target remains B = I-Delta0+Omega1, ordinary unrestricted shared-line G consistency of Q, and a literal accepting history for a fixed deterministic binary blank-tape machine.

## Result of the review

No unconditional construction of such a machine, and no theorem excluding every such machine, has been established here. The earlier exclusions do not prove a universal impossibility. The exact remaining requirement can be stated as a B-verified polynomial-time unary **bit detector**, without requiring it to print a refutation.

The distinction matters. An efficient supplied-proof compiler is insufficient. A polynomial-time refutation printer on unary length is sufficient but stronger than the generic condition. Full B does not have the level-one witnessing theorem used for the separate S1_2 comparison.

## Exact detector characterization

Write U(x) for the unary string of length |x|. This is an ordinary polynomial-time string operation. Let A be one fixed clocked deterministic algorithm on unary strings, returning zero or one. The following two statements must be theorems of the same B and the same ordinary proof predicate:

    forall p (Ref_G(Q,p) -> A(U(p)) = 1),
    forall x (A(U(x)) = 1 -> exists q Ref_G(Q,q)).

These statements avoid asserting that unary strings of every arbitrary numerical length exist in B. A receives only the length of x, not its bits.

The existence of such A and these two B proofs is equivalent, in the metatheory, to the requested existence of an arbitrary finite-state binary blank machine M and a B proof of

    exists D FlatHalt_M(D) <-> exists p Ref_G(Q,p).

Taking classical negations gives the requested consistency/nonhalting form.

From M to A, apply Parikh to

    forall p exists D (not Ref_G(Q,p) or FlatHalt_M(D)).

The matrix is bounded in the agreed presentation. A fixed B-language term bounds D, hence a fixed polynomial bounds |D| in |p|. The literal history records each step, so it also bounds the halting duration. A on unary n simulates M for that polynomial number of steps. B proves agreement between this simulation and any supplied accepting trace by determinism and bounded prefix induction. The simulation has polynomial time and can print its own polynomial-size literal prefix, so a positive answer gives the existential reverse implication.

From A to M, run A on unary stages 0,1,2,..., halting at the first positive stage. Through stage n, the total work is polynomial in n, including reset and stage-counter work. Encode the fixed finite work alphabet and tracks into fixed binary blocks. A conventional single-tape simulation by scans has polynomial overhead. Its full literal history through a polynomial number of physical steps has polynomial bit length.

For the forward B proof, a supplied refutation p funds the construction only through stage |p|. A positive answer there is guaranteed; if there was an earlier halt, use that actual prefix. No transitions are appended after halting. For the reverse B proof, an accepting physical trace includes an executed unary stage n and therefore funds a code x with |x|=n and the verified execution A(U(x))=1. Apply detector soundness. This direction does not require B to manufacture an arbitrary unary string from an unfunded numerical n.

These are bounded syntactic simulation arguments, not a replacement of the literal history by a compressed history. They assert the existence of an unrestricted finite compiled table, not a particular state count or an emitted compiler artifact.

## Polynomial slack and the missing witness selector

If desired replace A by the prefix disjunction of its answers through n. This adds a polynomial factor and makes the detector monotone. Then, at lengths supplied by an input x, existence of an ordinary refutation of at most |x| bits implies a positive answer.

Applying Parikh to the detector's soundness gives a fixed polynomial Q such that B proves

    A(U(x))=1 -> exists q (Ref_G(Q,q) and |q| <= Q(|x|+2)).

Thus the detector recognizes inconsistency within polynomial slack in proof length. This is still an existential statement. It does not produce q in polynomial time.

For our specific certificate architectures there is a stronger result. If the accepting computation has a B-verified polynomial-time replay into an ordinary B refutation, compose that replay with the separately witnessed B-to-Q comparison. Then a unary polynomial-time Q-refutation printer follows. The source of witnessing there is a fixed S1_2 proof of the ordinary consistency comparison. One cannot apply it to an arbitrary full-B proof of detector soundness and conclude that every detector has this stronger interface.

In particular, obtaining a B proof of the sentence "there exists a Q refutation" from a trace is not the same as obtaining an ordinary B refutation from the trace. Confusing those two outputs would incorrectly apply the witnessed comparison.

## Why the existing compression exclusion is not universal

Suppose B proves that every accepting run of duration t yields a bounded certificate c of numerical size at most a fixed polynomial in t. Suppose also that B proves, from Cert(c) alone, that an ordinary Q refutation exists, where Cert is bounded.

Parikh on this certificate-soundness theorem yields a Q refutation of polynomial bit length in |c|. Q-proof inclusion gives an ordinary B refutation with the same kind of bound. Since |c| is O(log(t+2)), the reverse refutation has polylogarithmic length in t.

The earlier shortest-refutation argument then applies. Compose ordinary B refutability with ordinary Q refutability and the forward machine theorem. Parikh bounds accepting duration polynomially in the length of any B refutation. A least B refutation would therefore yield a shorter B refutation above a fixed finite threshold. The finitely many smaller cases and Goedel II contradict external consistency of B.

This excludes dense numerical enumeration and other architectures with the stated short bounded certificate. It does not require an executable reverse witness extractor.

For an arbitrary M there is no reason for that short certificate to exist. Its full accepting history is itself a bounded certificate, but can contain polynomially many bits in t, rather than polylogarithmically many. Applying Parikh with that full history as input only gives a polynomial-in-history-size refutation. Composing two polynomial bounds does not shorten a least refutation.

A particularly tempting invalid step is to use the time t as the short certificate. Determinism says that M and t specify at most one run. It does not say that B can construct or verify the run within a witness box having polynomial bit length in |t|. A t-step literal history has at least order t bits. Every fixed smash-language term in t has only polynomially many bits in |t|, which is order log t. The formula

    exists D (FlatHalt_M(D) and duration(D)=t)

therefore cannot simply be treated as a bounded verification predicate in the short input t. That replacement assumes the missing capacity. A short description and a short B-verifiable bounded certificate are different objects.

The same issue persists under self-reference or padding. They do not invalidate Parikh's necessity. They might be ingredients of a future construction, but must actually prove the detector obligations or provide the required literal trace.

## Finite consistency does not settle the question

A polynomial simulation of a long fixed computation can give polynomial-size proofs of its concrete behavior. Such bounds are not automatically below the known lower bounds for finite consistency. In particular, a polynomial upper bound does not contradict a lower bound n^epsilon.

Pudlak's Theorem 4.8 gives feasible generators of finite-consistency proofs for finitely axiomatized sequential theories. Those are proof generators, not algorithms deciding the truth of their conclusions or extracting refutations. The theorem does not by itself construct this detector. Equally, the existence of those finite proof bounds rules out an argument claiming that every polynomial finite-consistency proof family is impossible.

The full B here is not assumed finitely axiomatized. The earlier finite-language correction remains in force.

## A precise sufficient complexity hypothesis

Suppose one fixed clocked polynomial-time circuit-SAT decision algorithm has both directions of correctness provable in B. Given unary n, construct the polynomial-size Boolean computation circuit for the ordinary Q verifier acting on an unknown n-bit proof string. The verifier uses explicit syntax and shared premise references; no truth test for quantified formulas is used.

The SAT decider applied to this circuit provides the required bit detector. A refutation gives an accepting assignment at its own bit length. A positive SAT answer gives a verifier input that is an ordinary refutation. The circuit construction and verifier simulation have bounded prefix proofs and polynomial capacities.

This is a conditional construction. External P=NP, without a B correctness proof for a particular algorithm, is not this hypothesis. The converse has not been shown: a detector for this one fixed inconsistency question is not thereby a general SAT solver or a uniform algorithm for arbitrary theorem proving.

## Source pins and interpretation

The peer paper ANY-STATE-UNARY-DETECTOR.md is accepted at the conventional paper level on the exact coding interfaces above. It produces no unconditional detector or machine. The current research status is "not established in this audit", not a claim that a literature survey has classified this exact existence problem as a known open problem.

Primary background:
- Buss, First-Order Proof Theory of Arithmetic, Theorem 1.2.7.1 and sections 1.3.1, 2.1.1, 3.2.2 and 4.3.1: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf
- Pudlak, Reflection principles, propositional proof systems, and theories, arXiv:2007.14835v1, Theorem 4.8: https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf
- Pudlak, Incompleteness in the finite domain, Theorem 3.1 for the finite-consistency lower and upper bounds: https://users.math.cas.cz/~pudlak/inco.pdf

The mathematical characterization and the scope distinctions above are this review's arguments. The cited theorems are not being described as an all-machine impossibility result.
