# Review of the unary refutation-finder characterization

27 November 2026. Reviewer: q218_review. B=I-Delta0+Omega1; ordinary Ref_G(Q), explicit syntax and shared proof lines remain fixed. This review is about the source portfolios and polynomial proof translations specified below. It is not a theorem about every conceivable blank machine.

## Exact statement

The proposed unary finder is one fixed ordinary deterministic multitape algorithm A with a fixed polynomial runtime bound. Its only input is 1^n. It can return failure when there is no relevant refutation. Its required correctness theorem is

    B proves: for every p, Ref_G(p) implies Ref_G(A(1^{|p|})).

The displayed function denotes the output in its exact bounded-computation graph. It does not receive p. The returned refutation need not equal p. In a consistent standard universe the implication has no refutation input; its B-internal proof, including nonstandard inputs, is the substantive requirement.

This is distinct from an algorithm supplied a proof and merely translating that proof. It is also distinct from general proof automatizability with varying conclusions or additional hypotheses.

## From polynomial portfolio coverage to a unary finder

Assume B verifies the fixed portfolio through every dyadic phase m within polynomial time in m, or accepts soundly earlier. Assume each successful skeleton has an explicit B-verifiable polynomial-time translation to an ordinary G refutation. Suppose B also proves that every ordinary refutation p implies an accepted phase m<=(|p|+2)^c, for fixed c.

On 1^n run the portfolio through the first dyadic phase at least (n+2)^c and at most 2(n+2)^c. On its first success run the stated ordinary proof translator. Otherwise return failure. This is a fixed algorithm. Its runtime and printed output are polynomial in n, provided the portfolio simulation and the ordinary translator have the stated explicit bounds. Under Ref_G(p), coverage and the polynomial source simulation prove that its output at n=|p| is a refutation.

B can fund this bounded computation: p supplies n bits, and fixed smash terms in p supply polynomial-in-n trace and output capacities. This is not an assertion that B proves unrestricted exponentiation in the numerical parameter n. It uses the supplied p with n=|p|.

## From a unary finder to portfolio coverage

Assume A and its correctness theorem as above. Use a fixed program F that receives binary n, constructs unary 1^n, runs A, verifies the resulting ordinary proof, and prints its ordinary-to-Horn skeleton when successful. If the ordinary-to-Horn translation is polynomial, then F has polynomial runtime and output length in the numerical n.

The portfolio's compiler must encode every fixed F with O(log(n+2)) bits of advice and polynomial runtime in n. A linear bound on descriptor bit length then puts the numerical descriptor below (n+2)^d for some fixed d. This needs the compiler's runtime theorem, not just a bound on descriptor length. A sufficiently large dyadic phase bounded by another fixed polynomial in n supplies both the descriptor index and its fuel. At n=|p| the finder theorem supplies success. All these reductions must be verified internally in B with the same explicit computation graphs.

Under these assumptions, the portfolio coverage property and the unary-finder property are equivalent. No construction of such an A is provided here. Reformulating the missing coverage theorem does not prove it.

## The ordinary extraction size issue

Parikh bounding alone is insufficient for the forward reduction. From a B proof that a halting history implies some ordinary refutation it gives a polynomial bound on the bit length of some refutation, but it does not produce a polynomial-time algorithm printing that refutation. Exhaustive search within the bound can take exponential time. Therefore the proposed equivalence is source-specific and retains its explicit ordinary extractor as a hypothesis.

I read the existing DAG-UI.md and DAG-QUANTIFIER.md. They address the relevant expansion problem by constructing new ordinary first-order formulas rather than unfolding the original shared formula DAG. Terms are interpreted using existential tuples of their defining equations, whose existence and uniqueness have finite shared-line proofs. Formula interpretation uses a signed game formula with one occurrence of the preceding stage. Node-specific heights and dummy edges preserve a common interpretation for each node. Quantifier compositionality is proved on explicit environment variables; term/formula substitution is proved locally from the supplied ST/SF auxiliary derivations. The final interpreted False is ordinary False.

This design avoids the immediate exponential tree-expansion objection. Its local sequent-to-Hilbert translation uses fixed Boolean templates, explicit projections and eigenvariable-safe quantifier rules, so the claimed fixed polynomial output is plausible at paper level. The exact constants, full code implementation, and all archived ordinary-calculus endpoints have not been independently replayed in this review. Treat those explicit translators as named source dependencies, not as a corollary of Parikh or of mere semantic soundness.

Sources read:
- consistency-calculus-20261119/q/astra62/DAG-UI.md
- consistency-calculus-20261119/q/astra62/DAG-QUANTIFIER.md
- consistency-calculus-20261119/q/astra62/horn.py

## Coarse sorts in successful skeleton solutions

I inspected all 49 clause patterns in horn.py. Every top-level constructor is a judgment constructor Th, Ne, NT, NF, ST or SF. Below those roots, all fixed constructors are objects O/L/R/Z/V/S/A/M/F/E/I/Q; all variables occur in object positions. No rule variable occurs in judgment-root position.

A skeleton equation identifies a premise root with an earlier conclusion root. Both are judgment roots. Decomposition therefore produces only object/object equations. This invariant prevents a judgment constructor from being forced below an object position. Defaulting an unconstrained object class to O preserves the coarse separation. Consequently a successful acyclic unifier solution can be emitted as a raw object fragment for the chart. Finer label/term/formula interpretation still uses the archived projections and the stated raw-chart semantics.

A joint chart may be stronger at exactly the same numerical phase than one descriptor. After polynomial rescaling, a universal portfolio can run that fixed polynomial chart itself and print a winning skeleton. Conversely, the preceding solution fragment lets one successful skeleton furnish a chart domain. These comparisons depend on the fixed-program compiler and the ordinary extraction contract above. They do not establish the unresolved polynomial coverage property.

## Review conclusion

The source-specific unary-finder characterization is sound under its named polynomial compiler and ordinary proof-translation hypotheses. No generic equivalence for arbitrary B-calibrated machines has been established. No new Q machine, accepting refutation, or qualifying state count follows from this characterization.
