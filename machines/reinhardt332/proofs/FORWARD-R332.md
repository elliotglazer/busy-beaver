# Soundness of the exact R332 source gate in ordinary ZFR

Let T be ordinary first-order ZF with a total nonidentity elementary self-embedding j for pure set theory. Separation and Collection allow j. Use Foundation, without Choice. For every numerical axiom of the pinned R332 gate, T has a proof of its translation under the decoding below. This is the direction that takes a halting computation to an ordinary refutation. The argument concerns a finite proof printer and works without a truth predicate for T. [Pinned receipt](../receipt.json) · [Exact tree checker](forward332.py)

## Decoding every natural number

Write C(a,b)=4 Cantor(a,b), using the donor's ordered Cantor pairing. The four numerical constructors have codes C(a,b), C(a,b)+1, C(a,b)+2 and C(a,b)+3. Their operations are implication, membership, universal quantification with **body a and binder b**, and the E atom. Set code 0 to a closed tautology. The only self-referential decoding is I(0,0)=0. Its two readings are provably equivalent. All immediate fields of a positive code are strictly smaller than it. There is therefore a translation for every possible register content, without a well-formedness assumption.

The admission bit g(0) is false. Codes 1,7,9,15 have bit true. On all remaining positive codes an implication has bit g(a)∧g(b), a quantifier has bit g(a), and atomic codes have bit false. This is bounded recursion on the **numeral**, regardless of whether the machine has derived a token for it. In particular g(2)=g(3)=false. The proof printer computes these bits outside its target formulas.

Decode implication and quantification by their ordinary operations. Membership is ordinary membership. At code 1=M(0,0) one may print closed falsity. Its equivalence to v₀∈v₀ is the fixed Foundation theorem. For the E constructor use the following table.

| Numerical fields | Decoded formula |
| --- | --- |
| a≠b | vₐ=vᵦ |
| a=b=k∈{2,3} | j(v₁)=vₖ |
| a=b=k otherwise, g(k) true | Closed truth |
| a=b=k otherwise, g(k) false | vₖ≠∅ |

Thus ∀vₖ E(k,k) has the constant truth value g(k). At a graph role it is false since a fixed object cannot equal all sets. In the nonadmitted default case the empty set supplies a counterexample. In all cases ∃vₖ E(k,k) holds. A graph value, any set, and a nonempty set respectively provide the required witnesses.

Every free label of the translation of a positive numeral n is strictly smaller than n. This follows from the field bound at the atoms and induction at the connectives. The graph atoms introduce the hidden label 1 only at indices with fields 2,2 or 3,3, whose codes exceed 1. Codes 0,1,2 are closed in this presentation; code 3=E(0,0) is v₀≠∅. Every admitted matrix is pure and has its free labels among 0,1,2. Binders on other labels cause no difficulty. After a further □0 only 1 and 2 can remain free.

## Donor heads

* A1 is universal distribution. A5 commutes universal binders, including coincident binders. A6 says ∃x∀x P implies P, valid for any formula P in ordinary nonempty first-order logic.
* A2 is ∃v_d E(h,d). Off the diagonal, copy the value of v_h. The diagonal cases were checked above.
* A3 is E(h,d)→M(a,h)→M(a,d). A4 is M(h,d)→E(h,a)→M(a,d). On distinct arguments to E they hold by actual equality. When those arguments coincide, the two membership assertions are identical. This covers graph diagonals and both kinds of certificate diagonal.
* A7 is an implicational tautology, even without its machine-side restriction u≤d. If h is false, d→h requires d false, but then (h→u)→d is false. The initial zero formula is true. Modus ponens and generalization preserve ordinary theorems.

## New gate conjuncts and the old hull

At a legal gate call p differs from d and h. The fresh-binder membership conjunct is therefore valid. Its equality counterpart is guarded by ¬∀1∀p E(p,1). When p=1 the guard is false because E11 is closed truth. When p≠1 its two arguments are genuine equality fields, so the guard is true because the universe has two distinct sets. Even the exceptional E22 and E33 then have all their free slots among 1 and h=d. Their truth is independent of p. The modal-4 clause ∀h P→∀h∀h P is valid for every P, including formulas containing j.

The four initial E(k,k) conjuncts are true by the specified seeds. The paired Horn conjunct asserts that g(d) implies both (i) g(h) implies the open certificate atom at I(h,d) and (ii) the open certificate at Q(h,d). Both conclusions have true admission bits under those antecedents. Neither conclusion can require a graph assertion. In particular Q(0,0)=2 is reached only with inadmissible body 0. There is no requirement to infer a negative admission statement inside the numerical search.

In the rotate conjunct, if g(p) is false the implication holds. Otherwise let q=∀0 p. It is pure with at most v₁ and v₂ free. At old values (a,b) of these two slots, E33 says old v₃=j(a). The first box guard E21 sets the new v₁ to b. E22 then sets new v₂ to j(b). E31 in the last box sets v₁ to old v₃. Thus q(a,b) gives q(j(a),j(b)) by exactly one instance of pure elementarity. A closed or unary input is covered by the same argument with an unused parameter.

For distinct d,h the old hull body is the pointed K schema for the decoded relation R(v_d,v_h) with its other free variables as parameters. Its hull binder p is genuinely fresh by the free-label bound. If R holds at the given point, seed the hull with its output. For each member already present and each of its subsets, collect all R-witnesses of least rank for that subset whenever there is a witness. For each such request the least rank is unique; all witnesses at that rank form a set by expanded Separation. Expanded Collection over a set of requests, followed by union, supplies the next stage. Iterate over ω by expanded Replacement and take the union of the stages. Every included element has an R-predecessor, the conditional seed belongs to the hull, and each eventual request has its witnesses by the next stage. If the seed relation fails the empty hull already suffices.

When d=h the ordinary binary reading of two independent coordinates would be incorrect. Its literal B subformula in this case says that if the unary matrix R has any realization then it has a realization in the hull C. The subset test in S compares the same object with itself. The predecessor clause P requires that if C is inhabited then R has a witness and B holds. At the original value v choose C={v} if R(v), and C=∅ otherwise. This proves both P and the conditional seed. This argument permits a common coordinate equal to the graph input 1 and uses the actual unary formula after that binding. [Donor hull expression](../../zf192/zf192.tex)

## Local progress and movement

The exact R332 gate requires witnesses x in slot 1 and y in slot 3 with v₀∈x, j(x)=y, x∈y, and Prog(p)→p, evaluated at those same witnesses. Here

    Prog(p) = ∀3 ([∀p (E(3,p) → ∀3 (M(3,p) → p))] → p).

For p≠3 the E(3,p) test is genuine equality. The decoded matrix has no free slot p. Hence the inner test copies the outer potential argument into a fresh holder and says the matrix holds of every member of that argument. Prog is the progressivity premise of ordinary set induction for the matrix viewed in slot 3. Expanded set induction follows from Foundation and expanded Separation on a transitive set containing a putative counterexample. It proves Prog(p)→p under every assignment of the other parameters. This covers p=0,1,2 as well, including p=1 that reuses the outer graph-input label as a *locally* bound holder. The matrix at p=1 is closed falsity. The membership implication inside the binder uses the indicated local values, and the graph and membership evidence outside its scope retains the chosen witnesses.

For p=3 the guard E(3,p) is the graph test E33. The matrix itself decodes to v₀≠∅ and is independent of slot 3. The innermost ∀3(M(3,3)→p) is true by Foundation. The bracketed premise is consequently true, and Prog(3) is equivalent to the matrix. Thus the required implication holds in this collision case too.

For any marker e=v₀, let β be the supremum of the ω-sequence of j-iterates starting at rank(e)+1. This sequence is a set by expanded recursion and Replacement. Elementary j is increasing on ordinals, fixes ω and its individual natural numbers, and sends this sequence to its shifted sequence entry by entry. Hence j(β)=β. A nonidentity elementary embedding moves an ordinal: if all ordinals were fixed, a least rank of a moved set would contradict Extensionality, since j preserves rank and all lower-rank sets would be fixed. Let κ be its least moved ordinal. Then κ<j(κ) and β+κ<β+j(κ). Choose x=V at stage β+κ and y=j(x). Their ranks show that e∈x∈y. The progress argument applied with these x,y proves the final conjunct. This uses no form of Choice and works with the model's own naturals.

## Finite proof printer

Suppose a certified trace of t machine steps yields the donor's numerical derivation ending in 1. Print a T theorem for each line. A gate line instantiates only the fixed proof templates above, using the decoded matrix for the expanded schemes and the particular admitted pure formula in the elementarity scheme. For duplicate or exceptional constructor codes print the corresponding fixed logical equivalence. Modus ponens and generalization are ordinary proof steps. The target proof ends in closed falsity. These are syntactic constructions; checking the printed proof does not invoke T-soundness.

A coarse elementary bound suffices. Every donor register update, including this fixed 527-operation emitter and Cantor stack operations, is bounded by (2+V)^K at current maximum V, for a fixed K. Inverses only reduce fields. A trace of t steps has at most a constant multiple of t completed simulation steps, so one can bound all intermediate numerical codes by a double exponential in O(t+1), allowing for a fixed initialization. Computing all admission bits up to such a code V by a bounded loop is elementary. A fully unfolded translation tree has at most 2^(V+1) nodes. Binary variable names, renaming, code comparisons and fixed proof-template substitutions fit inside a further fixed exponential. Proof lines can share earlier lines by index. Unfolding all sharing and converting an ordinary binary proof string to a standard elementary list coding add a fixed number of exponential levels. EFA proves totality of every operation in this fixed-height estimate. The trace-to-derivation step uses the native compiler's covered-transition invariant; this source audit verifies the decoded gate, not the entire simulation for all tape histories.

The independent program compares every literal conjunct and the complete old hull to the pinned source, hashes the physical table, and checks its row count. It also checks the free-label and admission bounds for all 65,536 codes below 2¹⁶, and the coincident-coordinate witness in 258 finite unary examples. These finite tests supplement the general arguments above. [Checker](forward332.py)
