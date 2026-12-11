# Compiling ordinary membership proofs to absolute lines · 6 December 2026 UTC

This is a syntactic supplement to [the positive argument](POSITIVE.md), [the initial relative argument](RELATIVE.md) and [the second interpretation](CALCULUS.md). It gives the middle map used by both routes in [the audit](README.md). The convention for verifying the construction in classical first-order PRA is in [the proof-code note](ARITHMETIC.md).

Let S be classical first-order logic with actual identity and membership, an empty object, adjunction and separation for every formula with parameters. Use a named Hilbert calculus with free parameters, the ordinary first-order logical and equality rules of [PAHilbert](logic/PAHilbert.lean), and only variables as terms. Form the set axioms first with separate slots, including a fresh output. Close or instantiate using logical rules. A membership proof here may use a conservative free-for test, or the usual one as explained below.

The target is the six rules of [JointSpec](logic/JointSpec.lean). Write iX for Q(i,X), use implication for I, and write X∨Y for (X→Y)→Y. Keep grammar trees, numerical labels and actual computed codes. Use no substitution rule on already numbered proofs. The aim is a primitive recursive construction, verifiable in PRA, of a proof ending at **the number 1** from an S proof ending in falsum.

## Absolute rules, relative rules and fresh labels

Use the finite positive proofs of K, S and Peirce in [Positive](logic/Positive.lean). Recompute every ordered instance at its operands. Its comparisons follow by transitivity of child bounds and 0≤n, or are the stated input comparisons discharged earlier in the template. This supplies arbitrary instances of positive classical implication tautologies. Only finitely many propositional proof patterns are needed. One may fix implicational proofs of their schematic forms by the classical implicational completeness theorem and replace variables in these K, S, Peirce proofs, rerunning the numerical suppliers at the resulting operands. For iterated contexts fold fixed implication patterns. An implication written under local hypotheses represents their discharged chain. Modus ponens in a context uses distribution of implication. Generalize only a proved theorem.

In fusion put b equal to the actual code p. Its inner disjunction is ap∨q. Whenever that is a theorem, two generalizations and fusion give

    (aba q → (q→p)) → p.

Hence both p∨q and p∨aba q. For q=(ap→p) the disjunction is a tautology. Under ap we have q→p, giving T, namely ap→p. Removing the outer two boxes by T gives the theorem rule from ap∨q to p∨a q. In particular q=(ap→B) gives positive symmetry

    p∨a(ap→B).

From X→Y take B=aY in symmetry at X. Obtain a(aX→aY)∨Y. The theorem rule gives (aX→aY)∨aY, hence aX→aY. This proves monotonicity on theorems. For U=aX→(a(X→Y)→aY), symmetry at X gives X∨aU. Symmetry at X→Y and monotonicity on permutation of the two hypotheses give (X→Y)∨aU. Thus Y∨aU and by the theorem rule U∨aY, yielding U. For Four use p=(aX→aaX), q=X. The inner disjunction is symmetry at X with B=aaX up to permutation. The longer consequence gives p∨abaX and monotonicity on T drops b. This gives p. All these steps are absolute.

Let F be Q(0,1). A relative theorem X is an absolute proof of F∨X. Write ¬X for X→F in relative reasoning. Lift any fixed classical implication inference with false constant F by putting F∨ in front of its premises and conclusion. The resulting curried formula is positively valid by the two Boolean cases on F. Thus relative propositional reasoning writes actual absolute lists. In particular F is relatively refutable. Absolute theorems give relative theorems.

Allow ordinary labels t of the form code(T) where T=(n 0→F), with n 0 meaning Q(n,0). Absolutely T and F imply each other by the theorem n 0. The codes are injective in n and exceed n by strict subterm bounds. Reserve two as anchors. Use an ordinary label beyond any given finite list by taking n above its maximum. Treat F as a **relative constant** in the working grammar. Any needed persistence of F follows from relative propositional logic. Labels at an incidence atom are numbers. A nested occurrence in a formula of that number is irrelevant to the two guard comparisons.

For k coding K with an absolute proof F→K, Four at 0 and monotonicity give F→0 K. Given a relative theorem X infer absolutely 0 K∨X. Use fusion with a=0, p=K, q=X. Its longer consequence and T with monotonicity give absolutely

    K∨k X.

This licenses relative theorem generalization at ordinary k. At any label where this generalization has been obtained, relative T, Four, distribution and symmetry yield the usual S5 rules. Indeed positive symmetry at ¬Y with B=F gives Y→i◇iY, with ◇iY=¬i¬Y. Its dual gives ◇i iY→Y. Monotonicity therefore makes diamond left adjoint to box on proved implications. Call X persistent at i if X→iX is proved relatively. Then ◇iX→◇i iX→X, so ¬X is persistent too. Thus persistence closes under Boolean operations. An i-witness proving an i-persistent conclusion can be discharged by this same implication. To carry A to an i-witness use A→iA and the distribution consequence iA∧◇iB→◇i(A∧B).

For ordinary t and arbitrary k we have relatively

    k t X → t k X.

Indeed lift the absolute theorem X→(kT∨X) through k t and use fusion at a=k,p=T. Under k t X it gives T∨k t k X. Apply T's absolute implication to F and drop the leading box by reflexivity. This uses no relative lifting at k. For a K as above suppose ◇t¬K is a relative theorem. Starting from relative X first get relative t X, then absolutely K∨k t X by the preceding construction. Thus relatively ¬K→t k X. Lift at t and use the witness to infer ◇t t k X and hence k X. This is relative generalization at k. Once available, the exchange implication reverses by duality and adjunction. Explicitly its dual gives ◇t◇k Z→◇k◇t Z. To derive t k X→k t X apply the two adjunctions, reducing to ◇t◇k(t k X)→X. Apply the dual implication there and cancel by counits. No universal rule about order of operators is needed.

## Pointed selection with guarded output

Use B(s,h)=¬M(s,h). In a gate at output d, source a, row h, put D and φ for the formulas numbered d and a. Put y=M(d,h), x=M(a,h), r=dφ. In relative logic under ¬D the gate gives both

    V = x→d x,       ◇d(h L ∧ (y→r) ∧ ¬D).

For witness notation the box must already admit the relative modal rules. The inference of V alone is propositional. Wherever ¬D holds the literal matrix L reduces to

    ((y→x) ∧ ¬r) ∨ (y ∧ φ).

At an ordinary output D is refutable unconditionally. Thus an incidence atom is persistent at an ordinary label absent from its two arguments, even when an argument is an exceptional label. For pure formulas made from relative constants, incidence, implication and admitted boxes (ordinary and at most one exceptional label), persistence at an absent ordinary name propagates through implication, through distinct boxes by exchange, and through rebinding at the same name by Four. This proves persistence for free absence. The identical induction works at an admitted exceptional name when the atom cases have been supplied and every other name is ordinary.

Fix ordinary source z and test h, output d distinct from both, and pure ordinary ψ with no free d. Choose ordinary t,j distinct and fresh from all those names, including bound names. Put E=M(t,j). The gate at output t and row j with source 0 gives ◇t E by projecting L at j, since r is a theorem. With source j it gives ◇t ¬E by the point, since r implies the refutable source. These are both permitted guards. Set

    K=(¬E→ψ)→F,       k=code(K).

This code exceeds t,j and all earlier names if the controls were chosen above them. Absolutely F→K by weakening. Relatively E→¬K, and under ¬E we have K↔¬ψ. The first control witness therefore supplies relative generalization at k. The following three uses must be kept in order.

1. Under E the gate at k with source t and row j gives V on E. Thus E→k E. Ordinary V gives E→h E, so E→k h ¬K by distribution on discharged implications. Now use the gate at k with source z and row h under E. In its k-witness both inner D occurrences are false throughout h, and φ is relatively refutable. Thus under E we have ◇k h(B(z,h)→B(k,h)). The conclusion is persistent at t by ordinary V and exchange, including on M(k,h). Discharge E by ◇t E. Likewise for each old atom M(s,r) avoiding t,j,k use the gate at k under E to get V there and discharge E at t. Hence k-persistence is available on all the old syntax required at the end.
2. Use the gate at ordinary d with source k and row h under ¬E. This condition persists at d,h. Under it both K and dK agree with ¬ψ. For the boxed direction lift the discharged implication ¬E→(¬ψ→K), using d-persistence of ¬ψ and ¬E. Hence the point and matrix give

       ◇d ((ψ→B(d,h)) ∧ h ((B(d,h)→ψ) ∧ ((B(k,h) ∧ ψ)→B(d,h)))).

   The displayed conclusion is persistent at t, including M(k,h). Discharge ¬E by ◇t ¬E **before** changing k.
3. At the k-witness of step 1 take the d-witness of step 2. Carry the boxed comparison under d by free absence and exchange. Combine rowwise and discharge k by persistence of the resulting old formula. This proves the same display with z in place of k. It is an unconditional relative theorem.

Each pointing invocation now ends without its exceptional label or controls in the conclusion. No need arises to commute two distinct exceptional boxes. All scope transfers above lift proved implications. In particular one cannot simply drop D in row scope from its initial failure.

## Ordinary variables, equality and representatives

Use two ordinary anchors v,u, distinct from the labels used for ordinary first-order variables. Define

    E(x,y) = v (B(x,v) ↔ B(y,v))
    S(v,x) = ◇u B(v,u) ∧ u (B(v,u) → E(u,x))
    D(x,y) = ◇v (S(v,x) ∧ B(y,v)).

Here E,S,D are new local abbreviations. In E(u,x) the v is rebound. Translate identity by E, membership x∈y by D, falsum by F, implication homomorphically and universal quantification by the appropriate box.

E is an equivalence by distribution. It is persistent at v by Four. Two representatives at the same v for ordinary x,y imply E(x,y). Use the u-witness, both boxed clauses, transitivity and discharge at u by absence. Equality of ordinary x,y carries S(v,x) to S(v,y) by transitivity under u. Hence it carries D in the first argument, using persistence of equality at v. For the second argument use the boxed comparison at the witnessing v, again preserving equality there. This handles repeated arguments by two consecutive steps.

An ordinary variable can be copied at any distinct ordinary variable label or at u. Use pointed selection with test v and property B(source,v), yielding a witness satisfying E(output,source). A copy at the same variable only needs reflexivity. To represent x, first take a u-copy of x. Use pointed selection with source x, output v, test u and property E(u,x), which has no free v because of rebinding. The current point gives B(v,u) at the selected v, hence ◇u B(v,u) by reflexivity. The upper row comparison gives the second clause of S(v,x). Discharge the initial u-witness since ◇v S(v,x) has no free u.

## Explicit comparison of multiple copies

Realize a formula A under any mapping σ of its finitely many free variables to ordinary variable labels. Different variables may map to the same label. Assign distinct fresh ordinary variable labels to the binders, by occurrence, extending the environment on descent. First compare realizations at σ and τ whose two binder pools are disjoint from each other and from **both** free images. Under the conjunction of E(σx,τx) for free x derive both implications.

* At atoms use the comparisons above. At falsum use identity. At implication use the two directions from each child. Pass down the smaller conjunction needed there.
* For a universal with respective binder labels i,j, let the bodies be P and Q. The child calculation compares P and Q under the outside conjunction Γ together with E(i,j), omitting unused hypotheses. Under Γ and iP prove Q by taking an i-copy of j. Carry Γ there, use iP there by Four and T, and apply the child comparison. Discharge i since Q has no free i. Generalize the discharged implication at j and distribute, since Γ and iP are j-independent. This gives jQ. Reverse symmetrically.

If the pools intersect, or one meets the other free image, first compare each side to its own fresh copy with the **same** free assignment, using reflexivity. Make the two new pools disjoint and outside all old pools and both free images. Compare these two copies. Each of the at most three comparisons is a single strict descent. This also gives exchange of bound names for the same free assignment. For capture-free variable substitution identify the target with a realization using the updated free mapping. At each variable leaf the nearest binder wins, and under a binder the protected slot is prepended. The usual free-for condition ensures this identification, including coalesced arguments. Use the comparisons if the chosen binder names differ.

For the actual proof lines use a common injective assignment of variables to ordinary labels off the anchors. For example take the ordinary labels above defined at indices 0,1 as anchors and use index x+2 for variable x. Keep the more general environments for comparisons. Thus ordinary universal specialization is available. Arrange the old binder i fresh even from the substituted label y. Take an i-copy of y, use the universal there, compare the body to the desired instance and discharge i by independence of that instance. Reflexivity and the same comparison give ordinary equality replacement. For generalization choose the old free slot as binder, freshening the inner pool first. Injectivity keeps it off the other free slots. Generalize there and use the comparison to restore the desired binder choices. A vacuous ordinary universal uses free absence for its vacuity axiom. Distribution uses aligned binder and body copies. Implication axioms, double negation and detachment are relative propositional steps, identifying repeated realizations by the same comparisons. These are the Hilbert logical rules. Equivalently, one can use curried assumptions and lift only when the eigenname is absent from the assumptions.

## Ordinary axiom instances

For the actual translated filter θ with a distinguished argument, set

    R(v)=◇j (S(v,j) ∧ θ(j))

with a fresh ordinary variable label j. Under S(v,t) this agrees with θ(t). Forward, carry S(v,t) into j, use uniqueness up to E and the comparison of copies, and discharge j. Backward, take a j-copy of t, carry the independent hypotheses there and transport them. Clean copies keep the parameters fixed even when their later instances coincide.

Given ordinary source z and point p, first take a representative of p at v. Apply the raw pointed theorem with source z, fresh output d, test v and property R(v). This property has no free d. Carry S(v,p) to the d-witness. There θ(p) implies D(p,d) by the point. For fresh t the boxed row clause gives D(t,d)→θ(t) and D(t,z)∧θ(t)→D(t,d). Indeed go to the relevant v-representative, retaining the row comparison there by Four and retaining the translated filter by free absence. Use the agreement of R and θ on representatives in the needed direction. Generalize these two implications at t after discharging their local hypotheses, since the outside hypotheses have no free t. Introduce existence at d by its diamond and discharge the first representative since the translated result has no free v. This is ordinary pointed existence with both universally quantified clauses at one common output.

Take θ impossible for an empty object. Take membership in z or equality to p for adjunction. Take membership in z conjoined with the desired filter for separation, using any point. The unused parameters can be discharged by vacuity and inhabitedness, also immediate from T in the relative calculus. Logical rules allow closures, instantiations and choices of distinct bound slots. For a refutation the final line proves F relatively. Its absolute output F∨F gives F by positive logic, then 1 by absolute T at zero. There is no use of explosion from absolute 1.

## Verification order

Keep all labels, grammar trees, assignments, actual shifted premise references, partial proof lists and final formulas at every call. A relative line is a checked absolute list ending in F∨X. Use the finite implication suppliers first, then absolute modal deductions, ordinary admission, the two controls, temporary admission and exchange. Atom stability at the temporary precedes the discharge in pointing. Absence traverses the actual pure syntax, recording at each node persistence at the requested label, with both signs. A box at the requested label uses Four, so no descent requiring a false absence assumption is made there. An atom tests the two numerical guards on its actual labels. On old syntax at the temporary the atom supplier is step 1. Pointing calls these previously defined procedures on the given property and its explicitly formed compounds. Copying and representative calculations call only completed pointing. The two-pool comparison descends the supplied first-order tree and uses the copy supplier at a universal. The set axioms then call comparisons on their actual matrices and pointing on the assembled property. Pointing never requests a first-order comparison of that property. Finally traverse the input derivation and append the corresponding segments.

This order admits fixed primitive recursive subroutines and bounded traversals as detailed in [the proof-code note](ARITHMETIC.md). In particular the two extra clean copies sit outside the recursive comparison and do not call the normalization step again. Numerical guards, absence tests, shifted reference correctness and the equality of each output with the requested realization are Boolean checks on these records. Verification at each new record follows by the indicated local proof operation from the earlier checks. An induction with the actual input environments recorded suffices. The construction uses no truth test on the supplied arithmetic or membership formulas.
