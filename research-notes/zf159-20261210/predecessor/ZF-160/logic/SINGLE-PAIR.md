# Constant bottoms and the recovery argument

Written AI review, 6 December 2026 UTC. **Accept the logical implication** from the inherited ZF refutation predicate to a proof of 1, with only the two designated bottoms replaced by the constant 2. No new Lean build, physical verification or count is claimed here.

[The target word](../target.txt) has 184 letters and SHA256 `46436650255b65deafed351e5acde1acf9d22da2823d8a38c50f11410eb9be63` without the newline. I checked that it replaces exactly the original Chime word's two intervals [34,39) and [180,185), both ddI++, by P++. Both guards stay. The argument was written against the earlier Chime proof. See the [adapted sources](../lean/) for this word.

## Local laws before any use of self-stability

Put D(i)=2 throughout. The A16 derivation in CMarker still gives explosion at D(i). Thus CWorld and CCan still produce the symmetric canonical frame with classical implication and genuine box truth. Use abstract incidence m(x,y) equal to the negation of M(x,y) off the diagonal, and define abstract diagonal incidence false. The copy relation e(x,y) is the negation of E(x,y) off the diagonal and reflexive by convention. No assumption on M(x,x) is needed. The encoding, formula richness by high tautological padding, and CAudit's project and packed statements remain available. Write i for truth of raw label i, and call an everywhere true label good.

A mark is any m(j,k), necessarily off diagonal. Call a world marked when some mark holds there. For distinct j,k different from i, VM and symmetry make the conjunction

    i ∧ m(j,k)

invariant in both directions of every i-step. In particular if i is active at a world with this mark then both persist, and all other off-diagonal incidences avoiding i preserve both signs on that step. For good i both signs persist unconditionally. A34 gives both one-way transports along e for any third test label as before.

At every marked world all ordered copies are available. Indeed to refute Q_x E(y,x), choose c high equivalent to that very formula, avoiding x,y and both endpoints of the mark. If it held then the c-step from packed preserves c by the preceding conjunction rule. Yet the next x-step witnesses failure of E(y,x). This proves marked copy including repeated indices. There is no requirement that x itself avoid the mark or be active.

## A finite formula guarding the two negative uses of richness

Fix three disjoint pairs (a,b) of good labels. Let Pop be the finite disjunction over them of

    ◇a ◇b m(a,b).

1. Every marked world satisfies Pop. Given m(j,k) choose a pair disjoint from j,k. Copy j into a and then k into b. Good VM retains the necessary marks, so the second copy is available. One-way transports give m(a,k) and then m(a,b).
2. At every Pop world, for *any* i, it is impossible to satisfy H = i ∧ ◇i ¬i. Suppose otherwise. Follow the witnessing a,b steps to m(a,b). There the formula L = ◇b ◇a H holds by symmetry. Take two distinct high labels d,t each equivalent to L, avoiding i,a,b. Copy a into d. The active movement rule preserves L and m(a,b), and transport gives m(d,b). Now copy b into t. Activity again preserves L and m(d,b), and transport gives m(d,t). Realize L, returning along b,a to some H world. These good moves preserve m(d,t). At that world i must persist along its i-step by the same mark, contradicting H. The returned world need not be the original world. This reasoning uses copies only after reaching the first mark.
3. Consequently a high c equivalent to Pop ∧ ¬bad is stable along its own steps. Wherever c holds, Pop holds and point 2 applies to i=c. Symmetry carries its falsity as well.

Here is the useful consequence. Suppose bad implies x is active and m(j,k), with x different from j,k. Start at bad and take a fresh c coding Pop ∧ ¬bad. Use packed at c,x,d, where d can be any other label than c. Obtain a c-step to v followed by an x-step to z with B, P and e(d,x) at z. By point 3, c is false at v. Apply B at z to the reverse x-step to v. There is an x-step from v to s with c false and m(x,c). Since s is marked, Pop holds there, hence bad holds there. In particular active x and m(j,k) return to v along the reverse step. Now v is marked too, so bad holds at v. Both persistences needed for further x-steps are available. This proves the simultaneous witness with bad at v and s. It avoids assuming any mark at v before B.

For a shorter formalization, choose just one good pair a,b outside x,j,k before selecting c, and take c distinct from a,b. The only marks used to infer Pop in this construction and the applications below are m(x,c) and m(j,k). Both avoid a,b. Point 1 then needs only its special case for marks disjoint from this pair. Point 2 already uses only one pair.

## Replacing the old proofs

**Local T.** At a world with x active and a mark m(j,k) avoiding x, every true raw formula p is possible under x. Otherwise use the preceding consequence with bad = p ∧ Q_x ¬p ∧ x ∧ m(j,k), and d=x. The p at s contradicts the box at v. Negating p gives local box elimination. This covers arbitrary encoded formulas.

**Bilateral transfer.** Use exactly CF.bilateral's hypotheses including its three previously unused marker hypotheses. Suppose e(x,y), active x, m(j,k) avoiding x, and a failure of converse for either incidence R tested at u, so ¬R(x) and R(y). For x=y this is already impossible. Let g conjoin these five facts. Take high d equivalent to ¬R(x) → g. Copy y into d. The mark and activity d persist, ¬R(x) persists, and thus g holds at this copy. Forward transport gives R(d). Set

    bad = g ∧ e(y,d) ∧ R(d).

Apply the simultaneous witness just proved with these x,d. At s transport m(x,c) twice to get m(d,c). Return it along x to v and forward to z by active VM, also carrying R(d) from v to z. Copy e(d,x) at z now gives m(x,c) and R(x). Local T at z for their conjunction supplies an x-neighbor t with both. P at z supplies a d-neighbor o of t with c false. The original mark persists to t through active x. Label d is active at t since R(x) holds. Hence m(j,k) and R(x) persist to o. There Pop holds and c fails, giving bad and therefore ¬R(x), a contradiction. All high labels in this argument avoid the named parameters, including j,k.

**Audit of remaining uses.** In the CF interface weaken cp to marked copy, replace fused and global self by the active movement rule and ordinary VM for good labels, and replace raw T by local T. Good VM also handles diagonal incidences by definition. In CF.congrPath, vacBound and T all calls to copy already carry a mark. The remaining path and pure substitution arguments use the bilateral result under precisely its marked hypotheses. In CSplit.seeds the first use of packed at a contradictory c and B gives m(a,c) before the first copy. This works even starting unmarked. The later good n step preserves the mark and P still gives the negative marker. CSplit.hasGap uses copies and raw box elimination under the mark with safe x. CTest.changeU and CJoin.takeHull copy under their displayed marks, and CTest.improveP uses raw T at a marked world with safe x. The final restore uses the ordinary high code for the negated slice, since its initial c move is already active with a disjoint mark. Do not insert Pop into this code. CEmbed's copies carry the mark. Thus the theorem-name translation and marked proof induction still exclude a comparison refutation in any nonempty canonical frame. Failure of a proof of 1 would provide just such a frame. All added formulas, paths and choices above are finite, uniform constructions available inside the same ZF argument as Chime.

*Editorial note.* This excerpt ends at the forward implication. The later [logical review](REPORT.md) and [Return](../lean/Return.lean) supply the converse for this precise construction. A separate variant considered in the original note is omitted.
