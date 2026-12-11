# Static review of the constant-free relative calculus

5 December 2026 UTC. Review began at 19:17:44. A direct generalization argument was found by 19:19:18. I checked relative-positive-20261205.md against bare-positive-20261205.md, lr-positive-review-20261205.md, gate-polarity-20261205.md, proof164-20261205.md and the displayed words in crest151.py. This is a paper review. I did no machine or kernel tests.

I find no mathematical break in the proposed proof. There is a shorter way to obtain all the required relative generalizations. It avoids the intermediate absolute stability of the temporary predicate, the fresh ordinary m, the normalization of representatives, and the separate admissibility test on every formula F→B. It also dispenses with the own-name rule in the proof of the translation. That rule is valid separately.

## Positive preliminaries and the printed scheme

Throughout, plus denotes an absolute proof in the positive calculus, and R(X) means an absolute proof of F∨X, with F=Q_0 ι and ι the eventual target 1. The connective ∨ abbreviates (X→Y)→Y. Relative negation is X→F. All statements below about local assumptions refer to chain implications in this relative calculus. Absolute necessitation is used only on actual theorems without a local hypothesis.

The postfix modal word in crest151.py splits as

    A AHCI DCI HCI DCC    DHCI AC AC DCI HCI DCC.

Its meaning is

    (A→(Q_h Q_d Q_h A→D)) → (Q_h Q_d ((Q_h D→A)→A)→D).

Thus swapping the two independent numerical operands and permuting the curried premises by positive logic gives the required

    HP J → ((HPH D → (D→A)) → A),
    J=(HA→D)→D,   P=Q_a, H=Q_h.

This parse says nothing about the obstructed physical decoder. The positive T proof specializes D=HA→A, so J is contraction and any boxed prefix of J is a theorem. Under HA one has D→A, yielding T without RM. An absolute theorem J therefore yields HD∨A by T through the first two boxes of HPH D. Applying this rule to the Peirce instance D=HA→B gives X∨H(HX→B) with X=A. From X→Y and that instance with B=HY, one gets H(HX→HY)∨Y, to which the same theorem rule gives HY∨(HX→HY) and hence HX→HY. Only unboxed positive implications have been rearranged before RM.

For K, the two uses of positive symmetry in bare-positive give X∨HU and (X→Y)∨HU where U=HX→(H(X→Y)→HY). These imply Y∨HU. The theorem rule gives HY∨U, hence U. For Four take A=HX→HHX, D=X. Positive symmetry gives J. The conclusion of L0 entails A∨HPH X, hence A∨HHX by T and RM, and finally A. The abbreviation J here is symmetric in its two disjuncts by positive logic. No negative principle is needed.

The own-name step in the original note is also valid. If A→HA, then J with D=A→B follows since A or A→B holds positively. Generalize J first at a then at h, and apply L0. The result gives A∨HPH D, then A∨P D by T outside and RM on T inside. With B=P A, commute the disjunction before the theorem rule at P. The result is P A∨(A→P A), which implies A→P A. This uses the actual code a of the chosen A, with no restriction on whether h equals a.

## A direct relative generalization lemma

Here is a useful strengthening. For k the actual code of K, assume an **absolute** proof of F→K. If R(X), then

    ⊢ K∨Q_k X.                                                  (1)

Indeed F→Q_0 F by positive Four and F→Q_0 K by absolute RM. Positive reasoning on F∨X now gives Q_0 K∨X. This is precisely J for A=K, D=X and H=Q_0. The just-derived L0 consequence gives K∨Q_0 Q_k Q_0 X, hence (1) by T and RM. There is no requirement that K itself be stable at any index. More generally it suffices to have F→Q_h K at a single h.

For every ordinary label k with K=Q_n 0→F we have absolute K↔F by the theorem Q_n 0. Thus (1) proves R(Q_k X) from R(X) immediately. It also applies to any other name coding a provable equivalent of F. Relative classical reasoning is valid since finite disjunction-lifted implication rules hold tautologically when F is true, and reduce to the original Boolean rules when F is false. In particular relative MP and every fixed implication-chain rule follow. Positive K, T, Four and symmetry with B=F therefore give their usual relative S5 versions at these labels, including diamond monotonicity. No absolute explosion from F or from ι is needed.

For any ordinary t and arbitrary k we have, even before k has relative generalization,

    R(Q_k Q_t X → Q_t Q_k X).                                  (2)

Use the modal head with its self formula A equal to the formula of code t and H=Q_k. Lift the **absolute** positive theorem X→J(A,X) under Q_k Q_t, then use L0 to give A∨Q_k Q_t Q_k X under the premise. T drops the first box, and A→F is absolute. This proves exactly (2), including its direction. The same calculation with t ranging over ordinary labels gives both orders between ordinary boxes. This step needs no relative lifting across k.

Now suppose F→K absolutely and for one ordinary t we have R(◇_t ¬K). Then Q_k admits unrestricted relative theorem generalization. Given R(X), first obtain R(Q_t X) at the ordinary t. Apply (1) with Q_t X as body. Relative reasoning with (2) gives

    R(¬K → Q_t Q_k X).

Use diamond monotonicity at t and the assumed diamond of ¬K to obtain R(◇_t Q_t Q_k X), hence R(Q_k X) by symmetry at t. The occurrence of Q_k X here is just a raw body for the known t-rules. This proves unrestricted relative generalization at k with no relative k-rule used in its own proof. Equivalently one can take any E with R(◇_t E) and R(E→¬K). This version also explains why lifting a local E hypothesis under k is unnecessary.

The original longer argument also works. In particular U,V absolutely stable at t imply absolute stability of U→V. From U∨Q_t(Q_t U→V), lift (Q_t U→V)→(U→V) using U→Q_t U. On the other disjunct use V→Q_t V and weakening. This justifies its use on F→Q_t B'. For the step to k the needed order of exchange is exactly (2). If one retains the original normalization argument, the case F true uses F→Q_m F and F→K₀, and the case F false uses the lifted relative theorem K₀→Q_m K₀. These are legitimate positive implication inferences. Formula (1) lets one skip the whole detour.

## Gate, markers and the actual cover

Write X=M(a,h), Y=M(d,h), R₀=X→D. In arithmetic, at any starting assignment with A false, restoring the original h and using absence of a from A shows Q_h A is false throughout the a,h rectangle. This remains correct when d=h, since the argument concerns A independently of D. In the ordinary bit interpretation the old source is then empty by irreflexivity, and the finite witness can still contain the selected distinguished point. For the shifted atom, strict dominance holds over the predecessor column as well. Every semantic argument needs to use that actual predecessor, as in lr-positive-review.

For the native implication set T₀=Q_h A and let U_W=Q_h((R₀→W)→Y). In relative reasoning

    (R₀→F) → (R₀→T₀),
    U_T₀ → U_F,
    (P→(U_F→(R₀→F))) → (P→(U_T₀→(R₀→T₀))).

The second line uses relative RM at h on the contravariant implication. Lift the third line at a. Both liftings are on relative theorems, without assuming ¬A. Then G under the relative assumption ¬A gives V and the failure of the outer box of the old matrix. V on its own follows just by relative propositional logic, for any h and any d satisfying the guard. Consequently V at ordinary outputs is available even for atoms containing a yet-unexamined temporary column. The full negative gate is required only when the row and output already admit relative generalization. Ordinary outputs are covered first.

Let i be the row probe and z the final output, distinct from i. Let y be the old ordinary source. The predicate B is on the ordinary fragment and z-free in the sense of no free z. Choose two ordinary control labels t,j distinct and above all the labels and syntax needed in this schema, and put E=M(t,j). Relative proofs of both ◇_t E and ◇_t ¬E follow as claimed. With source 0 the upper clause gives E at the witness by T at j and the theorem Q_t 0. With source j the point gives E→J where J is the formula of code j and implies F. The latter use has d=h=j and satisfies both actual inequalities. A different ordinary source also works.

Now choose simply

    K = (¬E→B)→F,      k=code(K).

The extra F∨ and theorem padding are unnecessary. Absolute F→K is weakening, and k is larger than t,j by strict domination through E. With the above fresh choice it exceeds all the required earlier names. Relatively E implies ¬K, and ¬E implies that ¬K is equivalent to B. The first t-diamond therefore proves admissibility of k by (1) and (2). Interchange between k and each ordinary box now follows in both directions. In particular one can reverse (2) by the adjunction of the two diamonds with their boxes using relative symmetry. This step may follow the proof of admissibility, whereas (2) itself precedes it.

Under E, use the old gate at output k, row i, source y. Its point is not needed. The lower clause and the relative refutation of the source formula imply

    ◇_k Q_i(m(i,y)→m(i,k)),      m(i,c)=¬M(c,i).

This is a consequence of E. Its conclusion is t-stable by ordinary V at t on M(y,i) and M(k,i), Boolean closure and interchange through k and i. Thus the unconditional diamond of E discharges E by symmetry at t. For every atom Y on old labels, the same argument discharges E in Y→Q_k Y, using V at t and interchange with k. The latter is the needed k-vacuity on the old fragment by induction, including negated conclusions. No vacuity at k is asserted for its own column.

For selection use source k, row i, output z. This gate is active without assumptions because the output formula implies F. Work under ¬E. Its stability at i and z follows from ordinary V and Boolean closure. At all needed rows ¬K↔B now holds. For the upper bound, ¬E and ¬B imply Q_z K using their z-stability and relative RM on the implication chain into K. Thus Q_z K→M(z,i) entails m(i,z)→B. The lower and point use B→¬K under ¬E. The resulting statement

    ◇_z [ Q_i((m(i,k)∧B)→m(i,z)) ∧
           Q_i(m(i,z)→B) ∧ (B→m(i,z)) ]

is t-stable, since B avoids both controls and V at t applies to M(k,i). Hence the second t-diamond discharges ¬E. It is important to discharge ¬E before eliminating the k witness. No use of a claim that K or E is k-stable is required.

Finally the witness cover Q_i(m(i,y)→m(i,k)) is stable at z by V on the old and temporary columns and interchange with i. One may therefore combine the two witnesses and replace the lower source k by y. The resulting selected-column statement has no k, so k-vacuity for its negation allows the cover witness to be discharged. In the two-sort pointed version the temporary representative G(t₀,i) for the distinguished object is retained at the chosen row, never generalized at i. It has no k or control names. This is exactly the use of cover, column copying and pointed selection in proof164. Copying into the opposite probe is allowed because that probe is an ordinary output distinct from i. Distinct temporary labels need never commute.

All extra templates here use bounded comparisons, fresh labels by maxima and the original postorder inductions. The two choices t,j may be local to each schema because its final statement omits them. No cyclic proof or name choice is needed. A final relative proof of F yields F∨F, then F and ι by T at 0. The paper primitive recursive interpretation is therefore unaffected by the simplification, subject to the same downstream proofs as the original note.

## Further strengthenings at 19:22 UTC

There are three independent extensions of the proof.

1. The lower and point need not use the same substitute for bottom. Keep U with T₀=Q_h A but use R₀→A alone at the point. The native matrix implication above uses (R₀→F)→(R₀→A) in the final consequent, still a relative tautology. In PA the point is evaluated with the original h and only a changed, so A remains false there. This removes the three letters HCI at that occurrence. The longer repeated physical group is broken, so no state saving follows by counting letters. The lower still needs the box for this argument, as the explicit arithmetic counterexample in gate-polarity shows.

2. The proof from a PA refutation may aim at **any raw formula J** by putting F=Q_0 J. Nothing in (1), (2), marker construction or selection depends on a property of ι beyond its role as a formula. In the relative interpretation F is a base constant with all required relative stabilities, irrespective of free occurrences inside J. T gives J at the end. This is a uniform primitive recursive proof of outright triviality of the native calculus from a PA refutation. In the other direction a native proof of an arbitrary J only gives its arithmetic interpretation, so the designated machine target still needs the ordinary falsum interpretation.

3. For this logical implication even the initial axiom 0 can be omitted if desired. Choose any fixed proved formula Ω, for example A7 with all operands zero. In lean/r152/Modal.lean the uses of ax0 in the positive proof discharge a freely chosen leading premise in luk4, luk9, luk16, luk22 and luk26. Instantiate that leading premise by Ω and detach on Ω. No numerical bound changes, as the bounds in those lemmas are independent of the leading premise. All other literal zeros within their derivations may stay as raw operands. Use Q_n Ω→F as the ordinary label formula and the theorem Ω as the source for ◇_t E with t,j above its code. The 0 in Q_0 J is only an index. Thus A7, L0, G and the two rules suffice as a logical system with no separate fixed true or false axiom. The ordinary PA152 scheduler supplies proved zero entries and still needs their own arithmetic justification. This last strengthening changes no claim about that scheduler.
