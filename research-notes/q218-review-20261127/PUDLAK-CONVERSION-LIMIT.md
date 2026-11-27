# Why an unconditional finite-consistency proof conversion cannot solve the Q target

27 November 2026. Additive independent review of the proposed use of Pudlak's finite-consistency proof generator. No earlier snapshot is changed.

Let B be the agreed conservative full bounded-induction presentation of I-Delta0+Omega1, let C be ordinary Con_G(Q), and let T be a fixed finite sequential theory for which B proves Con(T) -> C. Retain B's ordinary theorem C -> Con(B). Assume external consistency of B when invoking Goedel's second incompleteness theorem.

Pudlak's Theorem 4.8 supplies, under its stated finite sequential theory hypotheses, polynomial-time generators of ordinary T proofs of finite Con(T), with syntactic validity verifiable in S1_2. It does not make those proofs locally sound in B merely by checking their proof syntax.

Suppose there were a fixed standard i and a total clocked polynomial conversion, B-provably correct on that generated family, producing genuine G_i proofs of the actual finite-consistency tautologies tau_T,n. Here tau_T,n is the negation of a Boolean verifier circuit encoding existence of an ordinary T refutation of at most n bits, with its usual assignment witnesses. The circuit construction and its relation to the exact ordinary proof predicate must be proved in B; a weakened consistency surrogate is not sufficient.

Formulate uniform generation and conversion at n=|x|. S1_2's generator correctness lifts to B; the assumed B conversion yields a G_i proof of tau_T,|x| for every x. B proves reflection for this fixed G_i. It therefore proves that no T refutation has at most |x| bits, for every x. Given a putative T refutation p, instantiate x=p. This proves Con(T), hence C and Con(B), contradicting external consistency of B by Goedel II.

All computation and output bounds here are fixed polynomials in |x|. A fixed smash iterate supplies their codes. No claim that B constructs unary strings of every arbitrary numerical length n, and no use of unrestricted exponentiation, is made.

This excludes an UNCONDITIONAL B-certified conversion of the supplied finite-consistency proofs to locally sound fixed-G_i certificates. It does not exclude a generator or conversion whose correctness is proved only in B+C. Reflection applied under that assumption proves consistency under consistency; it does not remove C. Such B+C-qualified generation is the target in the separate proof-complexity characterization, not a contradiction to this note.

Nor is the detector's extensional standard language a usual complexity-hard language. Under the actual consistency of Q, a sound unary detector accepts no standard input. Constant rejection has the same standard language. The demanding property is that B proves its two exact implications even for the potentially nonstandard proof codes of its models. No P=NP, P=PSPACE or collapse of the bounded-arithmetic hierarchy follows merely by calling this fixed-Q detector polynomial time.

Primary sources checked:
- Pavel Pudlak, Reflection principles, propositional proof systems, and theories, arXiv:2007.14835v1, Theorem 4.8, printed p.23: https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf#page=23
- Jan Krajicek and Pavel Pudlak, Quantified propositional calculi and fragments of bounded arithmetic, 1990, Theorem 5.1 and Corollary 5.2 (fixed G_i reflection); Corollary 7.2 and Theorem 4.1(ii) for the separate feasible-simulation background: https://www2.karlin.mff.cuni.cz/~krajicek/scan11.pdf
- Samuel Buss, First-Order Proof Theory of Arithmetic, section 4.3.1 for the internal ordinary consistency comparison: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=61

Status: accepted conventional mathematical implication under the explicit presentation and circuit-comparison hypotheses. This is a limitation of a proposed conversion, not a no-machine theorem.