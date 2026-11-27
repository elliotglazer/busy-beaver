# Independent review: the strong-proof-system consequence of a Q machine

27 November 2026. This is an additive consequence, not an existence proof or a general impossibility theorem. It reviews the argument supplied by the search lane, with the consistency and history conventions in ANY-MACHINE-REVIEW.md.

Let B=I-Delta0+Omega1 in the agreed conservative full bounded-induction presentation, and C=Con_G(Q). Suppose some deterministic binary blank machine has B-provable equivalence between its literal-history nonhalting and C. The fixed-G_i certificate characterization then supplies a standard i>=1 and a clocked polynomial-time unary generator F such that B+C proves F(1^n) is a genuine G_i proof of the ordinary finite-Q-consistency tautology tau_n, with n supplied as a length resource. The certificate characterization is an input to this note; it is not being reproved here.

## Consequence

For some fixed standard j, G_j polynomially simulates the strong proof system Q_B on ordinary propositional formulas. The correctness of this simulation is provable in B+C. It is not thereby proved in B or S1_2.

Here Q_B means the polynomial-time proof relation in which d is an ordinary B proof of Taut(A), for quantifier-free propositional A. It is not the arithmetic theory Q. The full B axiom scheme is polynomial-time recognizable in the fixed presentation.

Define a new polynomial-time proof relation E(d,c,A). It checks that d is a Q_B proof of A, and c is a G_i proof of tau_N, for a fixed polynomial N in |d|+|A|. A disjoint Frege branch can be included if completeness is desired.

B proves 0-reflection for E. If a Boolean assignment falsifies A, it gives a polynomial-size ordinary B proof of not Taut(A), using the feasible computation machinery of its S1_2 subtheory. Combining this with d gives a B refutation of polynomial length. The accepted B-internal comparison from ordinary B refutability to ordinary Q refutability, followed by Parikh, gives a Q refutation of at most N bits. But reflection for the supplied fixed-G_i proof c excludes such a refutation. Hence every assignment satisfies A.

This argument only needs the existential polynomial-length comparison. An executable Q-refutation printer is not required to check E or prove its reflection. All proof and assignment operations other than that existential comparison are ordinary feasible syntax manipulations.

The single B proof of E-reflection lies in some finite level S2^{j+1}, after increasing j if necessary. Krajicek-Pudlak Corollary 7.2 gives an S1_2-provably correct polynomial simulation of E by G_j on quantifier-free conclusions. Given d,A, generate c=F(1^N), then apply this simulation. Under C, c is valid. This proves the claimed B+C-qualified simulation of Q_B.

## What this says about full G

A simulation of each fixed G_k, with a polynomial depending on k, is weaker than a single uniform simulation of full quantified-propositional G on quantifier-free conclusions. The latter also follows from the cited primary source, not from interchanging these quantifiers.

Pudlak's 2020 paper, the example after Corollary 4.11, explicitly states both that iEF polynomially simulates full G and that the strong system Q_{S1_2} simulates every fixed iterated implicitation i^k EF. Take the single fixed k=1. Inclusion of ordinary S1_2 proofs into B proofs gives Q_B >=_p Q_{S1_2} >=_p iEF >=_p G. Composing with the preceding result yields one external polynomial simulation G_j >=_p G for quantifier-free conclusions.

These are external polynomial simulations. Do not apply the arithmetic conservativity consequences of Krajicek-Pudlak Theorem 8.1, which require the indicated S1_2-provable simulation. Our construction's final correctness still uses C.

## Conditional obstruction, not a proved separation

For each fixed j, G_j is the corresponding weak proof system for the appropriate level S2^{j+1} on quantifier-free conclusions. Since Q_B includes Q_{S2^{j+1}}, the consequence above would collapse the strong-versus-weak distinction at some fixed level.

Pudlak explicitly conjectures that the strong proof system of a theory with an associated weak system is strictly stronger. That conjecture, if it holds at every such bounded-arithmetic level, therefore excludes the requested machine. The paper also explicitly says that Goedel's theorem alone does not exclude external polynomial equivalence. No unconditional separation or P-versus-NP consequence is asserted here.

This provides a source-backed proof-complexity condition on a successful construction. It does not provide the construction, a countermodel for all machines, or a new state bound.

## Primary sources

- Jan Krajicek and Pavel Pudlak, Quantified propositional calculi and fragments of bounded arithmetic (1990): proof-system and simulation definitions in sections 1-2, Theorem 4.1(ii), Theorem 5.1, Corollary 5.2, Corollary 7.2, and Theorem 8.1. https://www2.karlin.mff.cuni.cz/~krajicek/scan11.pdf
- Pavel Pudlak, Reflection principles, propositional proof systems, and theories, arXiv:2007.14835v1 (2020): section 4.2 Definition 5 and Fact 3 plus the following strictness conjecture; the example following Corollary 4.11 for uniform full G via iEF. https://iuuk.mff.cuni.cz/~koucky/EPAC/papers/TechRep-Pudlak-ArXiv-2007.14835.pdf

The conclusion is our composition of these published facts with the campaign's exact conditional machine characterization and ordinary consistency comparison. It is not quoted as a theorem of either source.