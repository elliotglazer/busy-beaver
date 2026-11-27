# Two tests of consistency-conditional certificate construction

This note examines two ways of using ordinary Cons(Q) to justify a polynomial-cost generator of finite consistency certificates. It leaves the ordinary G proof predicate, B and flat literal histories unchanged.

## Extending shorter certificates

Let V(c,n) be B-verifiably sound for absence of ordinary Q refutations of length ≤n. Let F be any fixed clocked polynomial-time unary program. Suppose the proposed proof of its validity at n requires consistency only at strictly shorter proof lengths, in the precise form

    B proves finiteCon_Q(<|x|) → V(F(1^{|x|}),|x|), for every x.

Under Cons(B) and the established ordinary comparison this cannot hold. Otherwise work in a model of B+¬Con_G(Q), which exists by ordinary second incompleteness and C→Con(B). Choose an alleged ordinary refutation p with smallest bitlength N. This choice needs only bounded minimization relative to a supplied first refutation: smaller numeric codes include every string of smaller bitlength, and Ref is bounded in its presented coding. All shorter-length consistency assertions now hold. Applying the proposed theorem at x=p yields a valid certificate for N. Local soundness excludes p. The same proof works with dyadic stages whose earlier proof-length hypotheses all lie below N and whose new certificate covers N.

Thus an informal appeal to consistency cannot justify a B-verified procedure which only consumes earlier shorter certificates and then certifies the next length. If B+Cons(Q) proves a general generator's success, Parikh applied to its contrapositive yields a *polynomial upper bound* on some refutation when it fails. The bound at the first failure forced by p cannot be assumed strictly below N.

A related constructive distinction applies if B verifies an explicit polynomial list of proposed refutation codes computed only from n, and proves that F(n) can fail only if one member of this list is a refutation. At n=|p| a genuine refutation forces failure by V's soundness. Checking the whole list and selecting its first genuine refutation gives a polynomial-time unary *proof-output finder*. Such a use of numerical candidates is stronger than the unary bit-detection theorem. A consistency argument using existential witnesses that are not supplied or feasibly computed cannot silently be replaced by this list.

## Explicit finite-world models of all short proofs

Consider a nonempty finite frame whose unary accessibility relation for each variable interprets universals, whose Boolean connectives are classical pointwise, and in which **every ordinary Q theorem having a proof of length at most n holds at all worlds**. This is a natural candidate for a single complete finite-consistency certificate. There is a polynomial P(m) for which any such frame at n=P(m) has at least 2^m worlds.

Choose variables x_1,...,x_m and let each bit b_j indicate either 0 or S0. For every bit string b of length m, ordinary Q proves

    ∃x_1 ... ∃x_m ∧_{j=1}^m (x_j = numeral(b_j)).

To print the proof, specialize equality reflexivity at the m chosen constants, join the m equations by a balanced classical conjunction, then introduce each existential in reverse order with its own constant as witness. In the primitive language ∃x A is ¬∀x¬A. Its introduction specializes the genuine UI formula on ∀x¬A and discharges the contradiction. The generator's local Hilbert blocks discharge one fixed-sized list of assumptions and reference the earlier roots once. Each formula contains polynomially many symbols; the total bitlength is bounded by a fixed polynomial in m, with binary variable indices and earlier premise indices. For each j an ordinary Q proof of (x_j=0)→((x_j=S0)→False) follows from equality symmetry, transitivity and successor-not-zero. Those statements have polynomial-size proofs as well.

At any initial world, the theorem for b demands an endpoint reached along the x_1,...,x_m relations satisfying all b_j equations. Two different b cannot share that endpoint, since a global incompatibility theorem holds there. Thus 2^m endpoints are needed. The number of possible paths does not help when two paths arrive at the same world. Any certificate that enumerates every world therefore has superpolynomial length along these values n=P(m).

finite_reflection_patterns.py emits the ordinary G proofs. The original verifier accepted all 62 patterns for m=1,...,5. It checked every corresponding incompatibility proof, each with 101 ordinary rows. A separate m=14 pattern used 461 rows. The general printer uses 34m−15 ordinary rows per pattern, before counting formula lengths. These tests concern ordinary proof formation. The exponential frame bound follows from the argument above, not from exhaustive frame enumeration.

There is a second way to obtain this size obstruction in the paired auxiliary theory while using a single coordinate binder. With arithmetic constants 0 and S0, take m leaf projections G_j(e) at balanced-tree depth ceil(log₂ m). For each b a tree of the m indicated constants, with zero padding when needed, is an explicit term of O(m) nodes. The already checked coordinate retractions give polynomial ordinary proofs that its m projections are the requested constants. Existential introduction yields ∃e∧_j[G_j(e)=numeral(b_j)]. Equality and successor-not-zero make two choices incompatible at one world. This variation only uses the auxiliary presentation with the two distinguished arithmetic constants and proved disequality. The ordinary Q proof above is independent of that presentation.

A succinct m-bit description can represent 2^m tuples, so the lower bound does not exclude a symbolic certificate or a G_i proof. A sparse frame intended to cover one relevant refutation does not promise to validate every short ordinary theorem. Neither the preceding example nor the cut-local argument decides the all-machine question.
