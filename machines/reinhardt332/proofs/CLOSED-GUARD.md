# The closed fresh-label guard in R342

The closed guard is C(p) = ¬□1□p E(p,1). The following paper derivation proves C(p) in the numerical calculus for every numeral p other than 1. Its inputs are the unmodified logical heads A1–A6, unconditional membership vacuity, the pointed-hull body at matrix code 1, and the marker-0 movement clause. The argument uses the closed guard of R342. R347 has the stronger single-quantifier guard ¬□p E(p,1), for which this deduction does not suffice. R342 table and receipt · [Source of A1–A7 and the pointed hull](../../zf192/zf192.tex)

## Derived modal operations

The donor derives K, S and Peirce from its restricted implicational head. These use the unchanged A7, modus ponens and arithmetic comparisons on the constructor inputs. A6 supplies explosion for the *actual* numerical F. Under assumption F, K gives X→F for X=□d(□dH→F). The result is ◇d□dH, and A6 gives H. Discharge F to obtain F→H. Peirce plus explosion gives ¬¬H→H. In particular the positive conjunct of an encoded gate is available. Given ¬(P→B), assume ¬P. From P the temporary assumption gives F and hence B by explosion, establishing P→B, a contradiction. Discharge ¬P and apply double-negation elimination to recover P. Each subsequent positively occurring antecedent in the gate chain is extracted by the same argument while putting earlier hypotheses into the implication. [Donor declarations `k`, `peirce`, `eqVacuity` and `memVacuity`](../../../research-notes/z-diagonal-chang-20261127/upstream-logic/Calculus/Generic/System.lean) · [Donor declarations `explosion` and `dne`](../../../research-notes/z-diagonal-chang-20261127/upstream-logic/Calculus/Generic/Logic.lean)

Write □i for numerical generalization at i, ◇i for ¬□i¬ and F for the numerical falsum 1. The rule for necessitation and A1 give monotonicity of both modalities on proved implications, and the normal implication □i(U→V) → (◇i U → ◇i V). If T→□i T is derivable, then ◇i T→T follows by diamond monotonicity and A6, which is ◇i□i T→T. Call the latter operation collapse. The donor's negation and universal vacuity lemmas propagate T→□i T through negation and through any further universal binder. The existential case follows by expanding ◇. For an atom M(x,y), unconditional membership vacuity applies whenever i differs from x and y. These are algebraic deductions in the numerical proof system. No step specializes □i T to T at an unchanged assignment.

Here are two copying templates for arbitrary labels.

* From M(s,t), with k distinct from s and t, derive ◇k M(s,k). A2 gives ◇k E(t,k). Membership vacuity gives □k M(s,t). Generalize A3 to □k(E(t,k) → M(s,t) → M(s,k)), then apply normal modal logic.
* From M(s,t), with k distinct from s and t, derive ◇k M(k,t). Use A2 for E(s,k), the same membership vacuity and A4. Both templates permit k=0 when their two displayed source labels differ from 0. Their use of F is the literal numerical connective used by A2 and A6.

## The empty and the edge

Fix h distinct from 1, and d distinct from 1. The native gate at A=1, H=h, D=d is available. Its old hull body occurs beneath the conjunction of the other gate conjuncts, so propositional calculus extracts its negation, as in the donor. The raw relation matrix is the number 1, which is F. In the hull notation of the ZF192 paper, the subformula Qd(F→S→F) is a theorem by generalizing the K instance F→S→F. Thus P is provably equivalent to □h ¬M(h,1). The other conjunct F→M(h,1) in the outer hull is an instance of the explosion theorem above. The negative of the remaining outer □1 body is therefore equivalent to

    ◇1 □h ¬M(h,1).

Replacing the subformulas under □ uses necessitation, A1 and propositional logic. No ordinary K model, derived equality axiom, or premise about the shape of S is required. This computation works for any chosen h≠1, including a fresh h≥4.

The mark-0, role-3 local movement conjunct contains ◇1◇3 with M(0,1) as one of its conjuncts. Project that conjunct and collapse ◇3 M(0,1) by unconditional membership vacuity. We obtain ◇1 M(0,1). These two deductions use separate legitimate choices of the gate's spare input numerals.

## Proving C(p) for p≥2

Copy the right end of M(0,1) into p by the first template. From ◇1 M(0,1) obtain ◇1◇p M(0,p). The formula ◇p M(0,p) is vacuous at 1 by membership and existential vacuity, so collapse at 1 gives the **theorem** ◇p M(0,p). This remains valid when p=2 or p=3. The A2 witness E(1,p) is off-diagonal. The two membership-vacuity uses have genuinely fresh labels. No diagonal graph atom occurs in either copy.

At a fixed 1-coordinate, □p E(p,1) and the theorem ◇p M(0,p) imply ◇p M(0,1), by necessitating the appropriate A3 and applying normal logic. Collapse this at p to obtain M(0,1). The second template with fresh h then gives ◇h M(h,1). Consequently the calculus proves

    □p E(p,1) → ◇h M(h,1).

Necessitate at 1 and use A1. The resulting implication from □1□p E(p,1) contradicts the derived empty theorem ◇1□h ¬M(h,1). This proves C(p) without using any instance of equality vacuity.

## Proving C(0)

Take distinct h,r≥4. The preceding argument gives C(h). The R342 guarded equality-vacuity conjunct now yields E(0,1)→□h E(0,1) because h differs from 0,1. By negation and universal vacuity this gives C(0)→□h C(0). This is the only equality-vacuity instance used in this last case, and its guard has already been proved.

Copy the left end of M(0,1) into h, then copy the right end of M(h,1) into 0. Modal monotonicity and the edge theorem give ◇1◇h◇0 M(h,0). Membership and existential vacuity allow collapse of the outer 1, proving ◇h◇0 M(h,0).

Put T=◇0 M(h,0). It is vacuous at 1. Under □0 E(0,1) and T, A3 gives ◇0 M(h,1). Collapse at 0 and copy the left end into r to obtain ◇r M(r,1). Necessitate this implication at 1. Use T→□1 T and the empty theorem with r as its test label. It follows that T→C(0). Applying ◇h and using ◇h T therefore gives ◇h C(0). The previously established vacuity C(0)→□h C(0) permits the final collapse. The fact that the numerical coding uses the same numeral 1 for proof-system falsum throughout creates no special case at □0 in these purely algebraic derivations.

The proof yields restored equality vacuity at every fresh binder other than 1. The graph tests truly have hidden input 1. The guard intentionally disables fresh-binder-1 vacuity for ordinary offdiagonal equality atoms as well. Any transfer argument requiring those instances still has to recover them or avoid them by its choice of labels and formulas. These templates concern the literal numerical proof rules. They do not by themselves identify a first-order quotient model or certify the complete machine.
