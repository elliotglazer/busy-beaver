# The two anchor stars preserve ZF refutation strength

Let S be the pinned calculus C with H2(h,d) restricted to h=0 or d=0. Keep all original raw gates, other heads, dominated rho8, MP, GEN and truth. Over ambient ZF, S derives code 1 iff C derives code 1. This concerns refutation only. The original numerical equality atoms do not become transitive, and the earlier mixed-equality countermodels still separate omitted H2 instances as individual theorems.

## Algebra available in S

Use f=code 1 and ordinary implication; use classical abbreviations for Boolean connectives and write box_i for U_i and diamond_i p for neg box_i neg p. The retained dominated implicational axiom with its numerical growth condition and MP supplies the ordinary implicational K, distribution and Peirce axioms, as in the original calculus. In particular it proves all purely implicational tautologies after arbitrary substitution. H6 proves f→p for any formula p: f implies (box_i(box_i p→f)→f), and H6 concludes p. Hence the Lindenbaum quotient by provable biconditional is Boolean, with f as bottom and code 0 as top. H1 and GEN give normal, meet-preserving boxes, so provable equivalence is a congruence under every box.

H6 in this algebra says diamond_i box_i p ≤ p; Boolean duality also gives p ≤ box_i diamond_i p. Thus diamond_i is left adjoint to box_i. H5, in both orders of its indices, commutes the boxes and hence commutes their dual diamonds. In particular

    diamond_0 box_z p ≤ box_z diamond_0 p,

because applying the adjunction at z reduces this to diamond_z diamond_0 box_z p = diamond_0 diamond_z box_z p ≤ diamond_0 p.

For each raw atomic P=M(i,j) or E(i,j), and each z different from both names, S proves P ≤ box_z P: the guarded gate with relation code z and names i,j contains that vacuity implication as a conjunct. This holds also for i=j, since the gate guards only z against i and j. By adjunction this is equivalent to diamond_z P ≤ P. Conjunctions of z-invariant predicates are z-invariant by meet preservation. If P ≤ box_z P, the preceding mixed inequality and monotonicity imply diamond_0 P ≤ box_z diamond_0 P. None of these arguments assumes genuine assignment-update coordinates.

## A translated equality on names different from 0

For nonzero distinct names h,d let Q(h,d)=diamond_0(E(h,0) and E(0,d)). Set Q(h,h)=top. A witness for each d exists by the restricted H2(0,d), so diamond_d top=top. This covers the equal-name case of the translated witness axiom.

When h≠d, put X=E(h,0), Y=E(0,d). The two stars give diamond_0 X=top and diamond_d Y=top. Also X ≤ box_d X. Normality gives box_d X and diamond_d Y ≤ diamond_d(X and Y), whence X ≤ diamond_d(X and Y). Applying diamond_0 and commuting diamonds yields top ≤ diamond_d Q(h,d). This supplies every translated H2.

For h,d,k different from the anchor, with k allowed to equal h or d, Q(h,d) transports membership in either coordinate. For example, if M(k,h) holds, its anchor invariance permits taking it inside the diamond_0 that witnesses Q. There H3 applied twice yields M(k,d). Finally diamond_0 M(k,d) ≤ M(k,d). H4 gives the same transport in the first coordinate. For h=d the desired implications are identities. If z is distinct from h,d,0, the two edge atoms defining Q are z-invariant. Closure under conjunction and diamond_0 proves Q(h,d) ≤ box_z Q(h,d).

Every nonanchor self-loop implies f. Indeed M(k,k) ≤ box_0 M(k,k), and diamond_0 E(k,0)=top. Inside the witnessed diamond, H3 gives M(k,0), then H4 gives M(0,0)=f. Since diamond_0 f=f, the result follows. This will identify the translated goal with the original goal.

## Translating numerical codes and the exact gate

The same natural number can designate a variable name, a formula, or the binder of a raw gate whose relation has that number as its code. Use one translation iota for both roles. Define iota(n) by strong recursion. The outermost constructor of iota(n) is I(U_n(0),B_n). The antecedent is a closed theorem. For n=0 use B_n=0 (the special truth). For positive n form B_n by translating its decoded constructor: implication is ordinary implication of the translated subformulas; a binder i becomes binder iota(i) on the translated body; M(i,j) becomes M(iota(i),iota(j)); E(i,j) becomes Q(iota(i),iota(j)). Every recursive operand is smaller by the four tagged Cantor constructors. The tag U_n(0) ensures all images are nonzero and injective, since the left operand of the outer implication uniquely recovers n. Each iota(n) is provably equivalent to B_n. The exceptional implication code I(0,0)=0 respects this equivalence since its body and top→top both denote top.

In particular iota(1) is equivalent to M(iota(0),iota(0)) and hence to f. Translating a Boolean or quantified expression gives its homomorphic image up to provable equivalence. The translated H1,H5,H6 follow from the corresponding schemas and the goal equivalence. H2,H3,H4 follow from the Q facts. Translated rho8 is an implicational tautology; there is no need for iota to preserve arithmetic order. Truth, MP and GEN transfer by provable equivalence, normality and the translated binder.

For a guarded gate at (a,d,h), take the literal S gate at (iota(a),iota(d),iota(h)). Injectivity preserves both guard comparisons. Its inserted relation has code exactly iota(a), as does the translated relation in the desired gate. Its distinguished bound name is also iota(a), exactly the translated name of a. Inspecting AXSymbolicResult.actualResult, the only explicit equality apart from occurrences internal to the relation a is the separate conjunct E(h,d)→U_a E(h,d). Replace that conjunct by its translated version Q(iota(h),iota(d))→U_iota(a) Q(iota(h),iota(d)), already proved above. The membership vacuity and the entire pointed-hull conjunct match under the literal source constructors, with translated falsity replaced by its proved equivalent f. More explicitly the raw root has shape neg(V_E→(V_M→box_a K)), classically equivalent to V_E and V_M and neg(box_a K). Thus replacing its first conjunct by another theorem is licensed. This also covers d=h. An original collision simply emits truth.

The translation and these finite proof constructions are computable on codes. Induction in ZF on any finite C derivation yields an S derivation of iota of its conclusion (the provable comparisons in the Lindenbaum algebra above mean precisely S-provability of their implication). In particular C refutation yields S refutation. Conversely all S axioms are C theorems and the rules agree. Composing with the retained internal ZF calibration for C gives the required ordinary-refutation comparison at calculus level.

This proof does not impose a kernel or blank-start conclusion on a cheaper literal implementation. A useful relaxation for source design follows immediately: any emitted witness family containing both stars and contained in the full H2 family has the same refutation strength, even if its off-star instances differ by input.

## Bounded source prices

The old H2 slot has three copy macros: index 120 supplies its source h, and 122/131 supply the two occurrences of d. In an exact two-star layout select using the third independent AX argument. On one branch both d copies execute and the h copy leaves zero; on the other branch the h copy executes and both d copies leave zero. Each guarded copy restores its selector register. This preserves the other heads, all stack slots, and the original arbitrary-parameter gate. Each surviving head2 code is still an implication, so the supplier and navigation residue conditions are unchanged; a supplier chooses the selector polarity as well as the desired remaining name. The unaffected six-/eight-shift administrative counts stay fixed.

twostar_price.py tested all six choices of distinct source, target and selector register, both polarities, and comparison layouts. Across 29 emitted candidates, exact two-star layouts started at 228 raw states; retaining extra instances using one guarded copy started at 218; nontrivial parameter renamings without a guard started at 220. The original unmodified full layout remains 207. These are raw counts from bounded splices, not physical simulation certificates or lower bounds for reassembled emitters.
