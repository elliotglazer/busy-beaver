# Self-reference, ordinary Löb provability, and short acceptance certificates

Date: 2026-11-27. Additive paper result. This note sharpens, without editing, the self-reference discussion in PRIMARY-LITERATURE-AND-FINITE-CERTIFICATES.md, SHA256 7f44caa3bb451dd3d35d35c8ef56bdf40ad24650aeee587a050d56566103c2a2.

## Fixed conventions

B is IΔ0+Ω1 in the conservative full bounded-induction presentation already fixed in B-PRESENTATION.md. Pr_B is ordinary arithmetized provability with the agreed explicit formula syntax and shared earlier proof lines. It is not a slow, cut-free, finite-depth, or specially relativized provability predicate. Write C_B = ¬Pr_B(⊥), C_Q = Con_G(Q), and use the established B theorem C_B↔C_Q.

For a fixed deterministic binary blank machine M, H_M is the existential sentence asserting a complete literal accepting history, and N_M = ¬H_M. No assertion that every numerical time has a coded full prefix is assumed.

## The candidate that motivated the check

One can propose a machine that numerically enumerates ordinary proofs of N_M and halts when one is found. Searching B proofs rather than Q proofs initially seems useful: a supplied accepting history can be proved as a concrete computation in B, and combined with the discovered B proof of N_M. That reverse argument uses the full history and by itself does not provide a small independently sound certificate.

The additional observation below uses the hypothesized calibration itself. Consequently it is legitimate in a reductio against that calibration, even though it is unavailable from the intended external behavior alone.

## Conditional local soundness from ordinary provability

Assume that a fixed B proof of H_M↔¬C_Q exists. Then B proves

    N_M → C_B.                                            (1)

Let A be either Q or B, with the ordinary feasible proof inclusion into B. For every supplied ordinary A proof q of N_M, B obtains Pr_B(N_M). Internal modus ponens with the fixed proof (1) gives Pr_B(C_B). Ordinary formalized Löb at ⊥ gives

    B ⊢ Pr_B(Pr_B(⊥)→⊥) → Pr_B(⊥),

and C_B is precisely the antecedent's internal implication. Therefore the assumed calibration yields the B theorem

    Prf_A(q,N_M) → Pr_B(⊥).                                (2)

This is an independently sound bounded acceptance predicate: its premise mentions q and the fixed sentence N_M, but no accepting execution. Composing the ordinary B/Q consistency comparison yields the corresponding existential ordinary Q refutation if desired.

The source interface for this use of provability is Buss, First-Order Proof Theory of Arithmetic, §2.1.2, printed pp.116–117, and §2.1.3, pp.117–118. The chapter proves the ordinary Hilbert–Bernays–Löb conditions in S1_2 for extensions T, including proof-checking introspection; its subsequent diagonal/Löb argument supplies the displayed formalized instance. Our B proof checker and the fixed feasible presentation transports fit this interface. This does not invoke full Sigma1 completeness of B or Q.

Primary source: https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookII/ChapterII.pdf#page=38 .

## Consequence for dense numerical proof search

Assume additionally that B proves every accepting full history of duration t contains an accepted ordinary A proof q of N_M with

    q ≤ (t+c)^d,                                          (3)

for fixed standard c,d. Numeric proof enumeration has this property: reaching the numerical candidate q entails at least a linear number of preceding enumeration events, up to fixed coding overhead. The assumption must be checked for the actual scheduler; it is not a generic property of proof generation.

Under external Cons(B), such a machine cannot have the supposed calibration.

Proof. By (2) and Parikh bounding with its false-premise dummy branch, there are fixed constants and exponent bounding the bitlength of some ordinary B refutation by a polynomial in |q|. Under calibration, a supplied ordinary B refutation r gives a complete accepting history; a second Parikh application bounds its duration by a polynomial in |r|. The full-history duration bound uses the agreed literal coding. Equation (3) then makes |q| = O(log(|r|+2)), so B proves that every ordinary B refutation has another of bitlength at most

    C (log(|r|+2)+1)^k

for fixed standard C,k. This is strictly shorter than |r| above a fixed standard threshold.

Use bounded minimization below a supplied refutation to choose a least-length one. The finitely many smaller codes below that threshold are not refutations under external Cons(B), and their rejection has a finite B proof. The displayed shortening now contradicts minimality. Thus B would prove C_B, contrary to ordinary second incompleteness. Equivalently the contradiction occurs in a model of B+¬C_B. No polynomial-time selector for the Parikh witnesses is required.

The same argument works when the search is for Q proofs: such a proof first embeds in B, and Löb is applied only to the ordinary B provability predicate. It is not necessary to assert Hilbert–Bernays–Löb conditions for a chosen raw Q predicate.

## Scope and correction ledger

1. The older statement that finding a proof of N_M alone is not automatically a sound short certificate remains true without the calibration hypothesis. This note supplies a new route to soundness under that hypothesis and therefore rules out the concrete dense self-proof search as a solution.
2. No effective fixed point or exact transition table is needed for the exclusion. Any purported finite table meeting the two displayed assumptions is covered. This is not a claim that a particular unconstructed table has been mechanically verified.
3. The argument does not cover every structured generator of proofs of N_M. A short scheduling index can generate a proof whose bitlength is polynomial in elapsed time and whose numerical value is exponential in that time. Then (3) need not hold, and an independently checkable short scheduling certificate is a further substantive requirement.
4. It does not exclude arbitrary calibrated machines. An arbitrary accepting history need not contain any ordinary proof of N_M at all.
5. It does not assert a general proof-complexity separation. The only external mathematical assumption in this scoped exclusion, beyond the fixed ordinary-predicate interfaces, is Cons(B).

## Remaining constructive route

The unsuccessful dense self-reference candidate should not be used as evidence of progress toward the forward history theorem. A structured generator or a conditionally successful root-certificate procedure must still be built and proved to meet the original target. In particular, B+Con(Q) correctness of a polynomial unary root-certificate generator is allowed, while B must prove the certificate's local soundness without Con(Q). Neither ordinary explosion nor a fixed-point identity supplies that generator. The missing lemma remains a polynomial deterministic coverage theorem, not merely an external equivalence of halting sets.