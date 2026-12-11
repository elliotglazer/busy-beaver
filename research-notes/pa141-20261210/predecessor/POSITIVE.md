# Positive calculus in the earlier presentation

## Exact absolute rules and ordinary PA validity

Retain the second numerical I, Q, M, theorem 0, ordered Łukasiewicz scheme, detachment and generalization. Write i X for Q(i,X). In the new unrestricted modal scheme b is the numerical code p used as label.

    ab((a p → q) → q) → ((aba q → (q → p)) → p)

In the new gate use fresh local notation. Output d differs numerically from source a and test h. Source may equal test. D and φ are the raw formulas numbered d and a. Put

    x=M(a,h)     y=M(d,h)     r=d φ
    V=x→d x      P=y→r
    L=((y→x)→r)→((y→(φ→D))→D)
    G=(V→d(h L→(P→D)))→D.

Use the ordinary interpretation of the second calculus (`CALCULUS.md`), including negative incidence, unshifted operands, 0 true and 1 false. If p fails here, a p fails throughout the ab rectangle by restoring a, since p has no occurrence of its own label b by strict subterm bounds, also if a=b. Thus the boxed premise forces ab q, giving q and aba q. This proves the modal scheme.

If D holds the gate follows. Otherwise D remains false through changes of d alone by the same strict bound. V holds by absence. Use the second PA bit-filter witness, selecting old members and the distinguished point wherever r is false. When a=h only the conditional point is needed by diagonal bit absence. This gives P and the original boxed matrix. At each test row the new L either has true consequent because D holds there, or reduces to the original L. Thus h L holds at the witness, where D is still false, refuting the output box in G. This argument does not require D to remain false after changing h. Use the old concrete full-induction bit construction with parameters, fresh saved point and ordinary proof emitter. Hence an absolute proof of 1 yields an ordinary PA refutation.

## Reverse syntactic transfer

Here are details of the splice to avoid silently using explosion from 1. Follow the initial positive and relative deductions (`relative-review-20261205.md`) only through admission and exchange. The gate below differs. Write X∨Y for (X→Y)→Y. the second unchanged ordered proof templates supply all classical positive implicational reasoning, including this disjunction. These are absolute deductions. In the modal rule the inner premise is a p ∨ q. When it is a theorem, generalize twice. The conclusion gives both p∨q and p∨aba q by positive logic.

* At q=(a p→p) the premise is contraction, and under a p the implication q→p holds. Obtain T, a p→p. Applying T twice now gives the theorem rule from a p∨q to p∨a q.
* Taking q=(a p→B) gives positive symmetry p∨a(a p→B). For a theorem X→Y use B=a Y to obtain Y∨a(a X→a Y). The theorem rule gives (a X→a Y)∨a Y, hence monotonicity on theorems.
* Set U=a X→(a(X→Y)→a Y). Positive symmetry with B=a(X→Y)→a Y gives X∨a U. With input X→Y and B=a X→a Y, permute the two hypotheses inside by monotonicity to get (X→Y)∨a U. Thus Y∨a U. The theorem rule gives U∨a Y, hence distribution U.
* Put p=(a X→aa X), q=X. Positive symmetry at X with B=aa X proves the inner premise. Thus p∨aba X, implying p∨aa X by T and monotonicity. This proves Four without any negation rule.

Set relative falsehood F=Q(0,1). A relative theorem X means an absolute proof of F∨X. Relative negation is implication to F. Classical propositional deductions lift by the two Boolean cases on F, implemented by positive templates. In particular F is relatively refutable. An ordinary label t has formula T₀=Q(n,0)→F, absolutely equivalent to F. Choose distinct such codes increasing beyond any required maxima, including two fixed anchors. Only designated ordinary labels and one temporary at a time need relative generalization.

For a label k coding K with absolute F→K, Four at zero and monotonicity give F→Q(0,K). Given relative X, infer absolutely Q(0,K)∨X. The modal consequence above at a=0,p=K,q=X gives K∨Q(0,Q(k,Q(0,X))), hence K∨k X by T and monotonicity. For ordinary k this licenses relative generalization. Relative distribution, T, Four and symmetry with B=F now give normal S5 at these labels. The persistence of an independent formula extends to its negation by symmetry. At any k even before admission we have relatively

    k t X → t k X

for ordinary t. Absolutely lift X→(k T₀∨X) through k t and use the modal axiom with p=T₀ and a=k. Under k t X this gives T₀∨k t k X, hence F∨t k X. In particular ordinary labels commute. If relatively ◇t ¬K, then k admits relative generalization too. Given relative X first generalize at t, then use the absolute K∨k t X above, and the one-way exchange. Thus relatively ¬K→t k X. Lift at t and use ◇t t k X→k X by symmetry. There is no presumption of relative lifting at k in this step. After admission, the reverse exchange follows by duality and reversing adjoints (symmetry gives diamond left adjoint to box, as in J). All uses of diamonds below are relative.

At an ordinary output the raw D is relatively refutable. Thus G gives V, and with ordinary test h it gives the original J selection witness. Indeed replace D everywhere by F using lifted theorem equivalences, then negate the output box and expand the curried implication. In particular V works even on atoms with a temporary source. For pure syntax use relative constants, ordinary incidence and admitted boxes. Persistence at an absent ordinary label follows on atoms from V, through Boolean operations by symmetry, under other boxes by exchange and at rebinding by Four. This yields free-absence vacuity. Treat F itself as a relatively refutable constant. No structural absence claim on the decoded internals of an ordinary label formula is needed.

Fix ordinary source z, ordinary test h and desired ordinary output d off both, allowing the appropriate anchors. Let ψ be pure with no free d. Choose distinct ordinary controls t,j fresh above the whole construction so far. Set E=M(t,j). At ordinary output t with row j, source 0 makes r and φ theorems and forces E by L at the witness, specializing at j. A refutable ordinary source off both forces ¬E by P. Thus both ◇t E and ◇t ¬E. Take

    K=(¬E→ψ)→F,       k=code(K).

Then F→K absolutely by weakening. Its code exceeds the controls. Relatively E implies ¬K, while under ¬E we have K equivalent to ¬ψ. The first diamond therefore admits k by the argument above. Exchange with ordinary labels now holds both ways.

Here is the extra check required by the two occurrences of D **inside** the row box. Under E, use G with output k, source t and test j. Since K fails, get V for E itself. Thus E→k E unconditionally. Also E→h E and E→d E by ordinary V. Consequently under E, K is false throughout the k,h scope as well as at the starting point. This justification precedes the cover and does not use it.

Under E apply G at output k to old source z and test h. It gives a k witness by the failed box. Carry E there and under h. Both D slots of L there reduce to false. Since the source formula is refutable, this yields the ordinary cover

    ◇k h (B(z,h) → B(k,h)),       B=¬M.

The cover is t-independent by ordinary V at t and exchange, so remove the hypothesis using ◇t E. Similarly for every old atom on labels avoiding t,j, G under E gives V at k when k is absent. Remove E by the same argument. Thus the final pointed statement, which uses only the old names and omits k entirely, will be k-independent by structural induction.

Apply ordinary-output selection with source k, output d, test h under ¬E. This condition persists at d,h. There K and its d-box are equivalent to ¬ψ by free absence of d in ψ. The point and matrix therefore give

    ◇d ((ψ→B(d,h)) ∧ h ((B(d,h)→ψ) ∧ ((B(k,h) ∧ ψ)→B(d,h)))).

This entire conclusion is t-independent, including the atom with source k, since V at ordinary t is unconditional. Discharge ¬E by its diamond. The resulting theorem can now be used at the k cover witness. Carry the boxed comparison under d by ordinary vacuity, compose rowwise, and discharge k by the independence just established. This is exactly the second pointed operation with B(z,h) in place of B(k,h). All carried local assumptions use proved persistence. Box lifting is on theorems after implication discharge.

Use the second subsequent ordinary interpretation unchanged in the relative calculus. Copies use the source membership property. Both test anchors are ordinary, and free absence permits rebinding in the representative equality. Replacement, adjunction, empty object and parameter separation use the already discharged pointed theorem, so no two temporary labels need commute. Translate falsum to F. The ordinary refutation thus yields a relative proof of F, i.e. an absolute proof of F∨F. Positive logic gives F, and absolute T at zero gives **numeral 1**. Only this absolute proof is sent to the machine compiler.

## Internal status and numerical theorem

Use the second internal maps (`TRANSFER.md`), sources and credit (`SOURCES.md`) and the initial positive proof as above. In particular import PA184 v3 at 0df5cbb4fed7458515137443e739ed7ef389a873 for the ordinary arithmetic interpretation through SetAx, the ordinary named proof emitter, and the proof-code comparisons including Foundation Peano's actual positive predicate. Replace the entire machine-specific language at those interfaces. No theory stronger than ordinary full first-order PA with parameters enters as the consistency hypothesis.

For internal verification store relative lines as actual absolute derivations ending in F∨X. Each relative rule above appends fixed positive templates with actual premise references, generalizing only the indicated absolute theorems. Admission at k is a fixed constructor using the already built ordinary control diamonds. Ordinary fresh labels use increasing numerical constructors, and the temporary is a direct syntax construction on the translated property. Apply bounded occurrence checks and the subterm induction to the actual labels. Vacuity, replacement, clean renaming and proof compilation traverse supplied trees with prior results stored, as in TRANSFER. The new template compositions, guard branches, prefix verifications and stopped trace expansions are primitive recursive. Verify the conjunction of the partial record checks by quantifier-free induction on computed prefixes, including earlier premise indices, scopes and discharged assumptions. This is a paper application of those syntactic inductions and imported ordinary comparisons to arbitrary internal records. It is not inferred from truth on standard witnesses or from the old abstract kernel.

With these dependencies classical first-order PRA proves equivalence of a literal blank halting history and existence of an ordinary PA refutation, without assuming consistency. Externally in ZFC assume syntactic Con(PA). The machine actually runs forever. For each standard n≥147 add unused legal rows and rename halt n. PA proves exact simulation through first halt by induction. A PA proof of an ordinary runtime BB(n) upper bound by any standard numeral b specializes to that table. PA can separately verify the actual continuing prefix through b, even for b=0. Determinism would yield a PA proof of nonhalting and hence, by the internal refutation-to-halt direction, its ordinary consistency, contradicting Gödel II. Therefore no such numeral bound or exact value is PA-provable. Existence of some bound is distinct. Ruling out a proof of the false existential halt by soundness uses additional Σ₁ soundness. No two-sided independence, global minimality or formal certification claim.
