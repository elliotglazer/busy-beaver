# Independent review of the exact HFS history obstruction

2026-11-19. Root accepts this as a conventional mathematical proof under the explicit presentation assumptions below. It is not a Lean proof. It closes the archived square-pair history convention, not the current Q190 goal for every conventional arithmetic halting predicate.

Reviewed worker argument: `q/astra62/HFS-OBSTRUCTION.md`. Root reread the complete prior inverse-lookup audit, checked the original halting-formula hash, checked the logarithmic inequalities and finite-proof construction, and verified the cited source statements.

## Statement and assumptions

Let B be I-Delta-0+Omega-1, presented in the conventional finite smash language as S_2. Use ordinary explicit formula trees and proofs encoded as binary strings, permitting references to earlier proof lines. Assume B is consistent. Use the ordinary Q proof predicate G and the internal comparison

    B proves: not Con(B) implies not Con_G(Q).

Buss, section 4.3.1, explicitly supplies Con(Q) -> Con(S_2) inside S^1_2 and I-Delta-0+Omega-1. If a different ordinary proof presentation is used, its internal feasible syntactic comparison must be supplied. This review does not replace ordinary consistency by a consistency notion with compressed formulas or restricted cuts.

Fix a deterministic binary machine M, a blank initial configuration, and a positive terminal control label H. Assume externally that M never halts. Let ExactHFSHalt(M) use the archived chronological square-pair vectors and actual HFS nthDef formula. Then

    B does not prove: not Con_G(Q) implies ExactHFSHalt(M).

The hypothesis that M is standard-nonhalting is essential. A machine which actually halts is not excluded by this one-way theorem. For a full correct equivalence with ordinary Q inconsistency, standard nonhalting follows from standard Q consistency and the sound standard interpretation of B.

## Exact source and bounded decoding

The original file is `PA196/Arithmetic/Machine/Exact/PAHaltingFormula.lean` at commit `407cdc356f6b586635e71ac92be394255f4bfea4`. Root checked SHA256 `3da08f49ee427e36a93d036be2cf7e9cf22d892a588af7dd957089f564d9c8d4` against the archived local copy. The prior `q195-halt-encoding/inverse-nth-audit.txt` has SHA256 `7a4ef667b3744c7a21dcbdd39059d0448966411a9fd2821e779c87284924a4d4`.

That audit proves one-way inverse lookup in B. Given v, construct a direct tail table of binary length O((|v|+1)^2) under an Omega-1 bound. A supplied nthDef witness agrees with the direct table by bounded induction on that witness's own finite approximation sequence. This requires no collection of the unbounded nthDef witnesses across time. The three vectors can therefore be retained in a direct run certificate with a bounded matrix. Its transition fields and auxiliary variables are bounded by the supplied vectors or fixed elementary bounds. Only three direct tail tables are needed.

This use of inverse lookup is important. Parikh bounding is applied to the bounded direct certificate, not to the original HFS fixpoint formula.

## The stronger time bound

For the actual square pairing Sq(a,b),

    v = 1 + Sq(a,b) implies v >= b*b + 1,

where b is tail(v). Let a_0=q and a_(i+1)=tail(a_i) in the supplied direct table. Terminal lookup has positive head H at index t. Out-of-range lookup is zero, so t is a real table index and a_t>=3. Every preceding a_i is also at least 3.

Write L(x)=floor(log_2 x) for x>=1 and g(x)=L(L(x)) for x>=2. When b>=2 and v>=b*b, the bounded logarithm laws give

    L(v) >= 2 L(b), hence g(v) >= g(b)+1.

Both steps use existing powers bounded by the supplied numbers. They do not presuppose a variable-height exponential or a sequence of new unbounded values. Bounded induction on the already supplied tail table gives

    g(q) >= t + g(a_t) >= t.

Thus the duration is bounded by the double logarithm of the numeric control-vector code, equivalently by O(log |q|). This is stronger than the older inverse audit's O(|q|) duration bound.

## Parikh bounding and finite self-consistency

Suppose the claimed forward implication were B-provable. Compose it with the ordinary self-consistency comparison and bounded direct decoding. A refutation u of B would yield a bounded-matrix accepting direct certificate W which includes q. Parikh's theorem gives a fixed term bound. Finite smash terms have polynomial bit growth, so for fixed C,k,

    |q| <= |W| <= C(|u|+2)^k.

Consequently B would prove that any self-refutation of bit length at most n forces an accepting direct run within K(1+|n|) transitions, for a fixed K. The unbounded variable u is the hypothetical proof code; n is its bit-length bound. Confusing these two quantities would invalidate the contradiction.

For each standard n set s=K(1+|n|). Since M does not halt, its first s transitions are a concrete nonhalting prefix. Each actual tape zipper has O(s) bits. There is an ordinary B proof of polynomial-in-s length excluding every accepting direct run of length at most s:

1. Keep the alleged vectors and tables as variables. At time zero their lookup is the blank configuration.
2. For each standard j<s, use the transition clause and determinism to show that, if the alleged run reaches time j+1, its lookup is the actual configuration at j+1.
3. Binary arithmetic for these concrete configurations uses polynomial-in-s proofs. Prior universal conclusions are reused by line references, not copied as proof trees.
4. The finite alternatives t=0,...,s all have nonterminal control states, contradicting the alleged terminal lookup.

Unknown huge vector codes are never printed. This is a family of ordinary finite proofs constructed externally, with polynomial size in s. It does not assume a uniform B proof of M's nonhalting.

Combining these prefix proofs with the hypothetical fixed implication would produce B proofs of finite Con_B(n) of size polynomial in log(n+2). Pudlak's Theorem 3.1(1) supplies a lower bound n^epsilon for a consistent theory in this class. His section 2.4 uses binary proof strings with ordinary formula trees and shared earlier proof lines, matching the convention here. These bounds contradict each other for sufficiently large standard n.

## Scope of the accepted result

The proof does not depend on a machine-state bound, a particular search algorithm, or an efficient extraction of a Q proof from a run. Its extra restriction comes entirely from the archived square-pair chronological vectors. Dense explicit histories do not supply the double-logarithmic time bound; the same argument does not exclude them.

The worker separately checked historical target manifests. They freeze older endpoints, including Q218's own HFS formula, but do not freeze the current future Q190 optimization to that convention. The current user goal asks for a machine whose ordinary inconsistency comparison is provable in B. No all-machine impossibility for that goal is claimed. Any alternative coding still needs its own literal-machine meaning and internal comparison; circuit-tableau consistency is not an authorized replacement.

Primary sources checked during this review:

- [Buss, First-order proof theory of arithmetic](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf), sections 1.2.7.1 and 4.3.1, and the polynomial bit growth discussion at section 1.3.1.
- [Pudlak, Incompleteness in the finite domain](https://users.math.cas.cz/~pudlak/inco.pdf), sections 2.1 and 2.4 and Theorem 3.1(1).

The application to this exact HFS encoding and the double-logarithmic duration argument are deductions of this campaign, not claims quoted from those sources.
