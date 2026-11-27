# The fixed-source-zero equality witness is insufficient

Let C0 retain all six ZF207 heads except that H2 is supplied only as H2(0,d), for every target binder d. Equivalently this schema says ∃d E(0,d), with negation expressed against code 1. ZF proves that C0 has no derivation of code 1. The following many-sorted interpretation is built inside ambient ZF, without an ordinary ZF model or a consistency hypothesis.

## Finite sorts and membership

One sort D_i corresponds to each numerical variable name i. D_0 has just e. Its sole object, regarded as a membership column, accepts every object from every positive sort, and rejects e itself. This is allowed: membership in this interpretation is a family of binary predicates indexed by the two variable names.

Define the other sorts by finite recursion. Given the earlier D_i and the distinguished points w_i for 0<i<n, a column in D_n is a tuple

    (S_0,...,S_(n-1); b),   where S_i ⊆ D_i and b ∈ {0,1}.

The only admission condition is that, if e belongs to S_0, then b=1 and w_i belongs to S_i for every 0<i<n. On a row of sort i<n this column tests membership in S_i; on every row of sort i≥n it returns b. The empty column belongs to D_n. The full column (all S_i entire, b=1) also belongs and is called w_n. All these domains are finite nonempty sets, uniformly definable in ZF. A globally defined assignment exists by choosing the distinguished points, and satisfaction only needs the finitely many coordinates appearing in a formula.

Interpret M(i,j) with this row and column convention, and U_i as genuine universal quantification over D_i, updating coordinate i. Interpret implication classically and code 0 as truth. E(0,0) is true. At d>0, E(0,d) holds exactly when the d-coordinate is w_d. Every equality atom with first name different from 0 is false. Code 1 is M(0,0), hence always false.

## The heads and rules

H2(0,0) holds and each positive d has witness w_d. To check the other equality heads, consider a true E(0,d) with d>0. Every membership column accepting e on its sort-zero row accepts w_d on its sort-d row. For a positive column of sort j>d this is its admission condition on S_d. For a positive column of sort j≤d it follows from b=1. The column of sort 0 rejects e. Conversely, every point belonging to the column e belongs to the column w_d, which is full. These two monotonicity facts are precisely the row and column implications in H4 and H3. They remain valid when some coordinates are the same. E(0,0) gives tautologies.

H1 is universal distribution; H5 follows because independent coordinate updates commute (and same-coordinate nested universals agree). H6 states (∃d ∀d h)→h, valid since the starting assignment is among the d-variants of a d-variant. Rho8 is a classical tautology. Truth at every assignment is preserved by MP and GEN.

## The exact guarded gate

An accepted raw gate has a≠h,d. Decode a as a relation formula R. Every variable name occurring freely in R is strictly less than a by the tagged Cantor coding; a=0 is truth. For d≠h and fixed values of the other coordinates, put

    S = {z ∈ D_h | some p ∈ D_d satisfies R with d=p and h=z}.

For d=h put S={z ∈ D_h | R at h=z}. R is independent of the coordinate a. A witness C∈D_a exists whose membership on the entire h-sort is exactly S:

* If a=0, h>0 and R is truth, so S=D_h. The distinguished e has precisely the required full h-column. This is the special code-zero case.
* If h>a>0, R has no free h. Thus S is empty or full. Choose the empty or the full column in D_a. This remains true if d=h.
* If 0<h<a, choose S_h=S, all other components empty including S_0, and b=0. There is no admission constraint left.
* If h=0<a, the sort has one point and an empty or full column suffices.

To check the use of this witness against AXSymbolicResult.actualResult, first observe that the two explicit equality/membership vacuity implications are true: the distinguished a-binder alters neither h nor d. After these two clauses the raw gate says that a column C satisfies a closure clause and the pointed clause. The pointed clause R→h∈C holds by definition of S. In the closure clause, given z∈C choose p with R(p,z). For any further u,v satisfying the internal antecedents, R(u,v) implies v∈S, so choose w=v: both R(u,w) and w∈C hold. This discharges the consequent regardless of the intervening subset comparison. When d=h the outer binder reuses the same name: choose p=z with R(p). The inner requirement for v with R(v) again takes w=v; R does not depend on a. This checks the shadowed binders without treating identical names as independent coordinates. Collision cases return true code zero. The decoded literal nest can be printed by decode_star.py.

## Consequence and source pricing

The interpretation, its satisfaction recursion and induction on finite C0 derivations are available in ZF. Since all axioms are valid and code 1 is always false, ZF proves no C0 refutation exists. An honest literal enumerator for C0 therefore cannot satisfy the requested ZF-internal equivalence to ordinary ZF inconsistency if ZF is consistent, by the second incompleteness theorem. The existence of an everywhere-dominating witness for the anchor does not identify the other finite sorts; the scalar gate can code its needed range in a new sort above the free names.

In the pinned AX stream, macro 119 pushes the previous top and leaves zero. Macro 120 copies H at PCs 1696..1702. Removing only its effect therefore replaces H by the required numerical variable name 0 while preserving the slot. Of 136 closed-splice layouts the smallest raw source compiler output had 219 states. Guarding the seven instructions by a known-zero register at their entry produced two raw 218-state graphs (CD6 or CD1). Erasing only those seven leaves produced 221. These are raw graph prices without runtime acceptance; the mathematical obstruction applies independently of their sizes.
