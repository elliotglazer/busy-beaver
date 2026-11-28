# Removing primitive equality from the CADJ gate

Write x=3, y=4, z=2 and t=1 for the four distinct literal labels in the 226-state donor. Let k be a fresh probe, for example k=5. Let B(t,y) be the conjunction of two universal biconditionals at k saying that the two objects agree as elements and as containers. This is PA196.Logic.neighborhoodEquality. The argument below converts the fixed theory gate to its B version before any substitution or bound-renaming on that gate.

## Pure membership logic

Symmetry of raw E is projected from a guarded bundle by choosing its spare label different from both arguments. With the donor's H3 and H4, this transports M both ways in each position. For E(a,b) with probe k distinct from a,b, use atomic E-vacuity to carry E(a,b) under the k binder. Generalize each of the two membership biconditionals and combine them to derive E(a,b) implies B(a,b). For the reverse orientation of an existential E-witness use symmetry under existential monotonicity. Thus raw H2 provides the neighborhood witnesses used in Relational/Alpha.lean. These arguments use E only in the fixed labels of their displayed unquantified hypothesis or in the original H2 witness.

For clarity, an alternative way to specialize any pure-membership formula is to prove its two conditional replacement directions under raw E(a,b) by syntax recursion. The atomic case is precisely the membership transport above. The implication case interchanges the two directions in its antecedent. A fresh universal binder uses atomic E-vacuity, generalization and two distributions. For a hygienic replacement of x by y, reorder the resulting implication and apply the raw witness and Context.existsElim as in Relational/Alpha.lean. The consequent after replacement omits x. Ordinary bound renaming follows by opposite fresh substitutions and generalization. Raw equality never occurs in the formula being specialized. The resulting rules apply in particular to the membership-only formula B and to its congruence applications. Formula 1, also M(0,0), has vacuity by explosion for every binder. When translating a written self-loop M(0,0) as a membership atom use the membership transport rules for its raw numeric code. For other occurrences of 1 used as bottom use explosion.

## Converting the fixed gate

Use the abbreviations A=M(t,z), L=M(t,x), P=E(t,y), J=M(y,z). Let G(z) be the actual universal at t with matrix A iff (L implies P), after propositional simplification. Let U(z) be its counterpart with B(t,y) in place of P. Obtain the implication G(z) implies U(z) as follows.

1. The matrix implies P implies A. The raw membership rules and symmetry give P implies (A implies J). Combine the two, generalize the resulting closed implication at t, and use universal distribution against G(z) to obtain forall t (P implies J).
2. The original H2 gives exists t E(y,t). Symmetry and existential monotonicity give exists t P. The consequence J is vacuous at t because y,z,t are distinct numerical labels. Context.existsElim therefore gives J from G(z). In this step the assumption G(z) is used after universal distribution; there is no inference that generalizes an open assumption.
3. The closed implication P implies B(t,y) was derived above. The pure-membership compiler also gives B(t,y) implies (J implies A), using the outgoing incidence biconditional instantiated at z. At the propositional level the old matrix, J and these two implications imply A iff (L implies B(t,y)). If L fails, the old matrix already gives A. If B holds, J gives A. Conversely A and L give P and hence B. Generalize this closed matrix implication at t and distribute. G(z) supplies the old matrix in its box, and J supplies its box by vacuity. This proves U(z).
4. Apply existential monotonicity in z to the closed implication G(z) implies U(z). The projected theory axiom is exists z G(z), so obtain exists z U(z). Generalize at x and y. The entire formula is now in the pure-membership language, with equality represented by B. All subsequent relabeling, cuts and substitutions use the pure-membership compiler.

The emitter prints a propositionally simplified encoding of the quantified biconditional. The simplifier rules are double-negation elimination and contraposition of two negations. For each fixed simplification step, implication congruence, normal boxes and the induced existential congruence lift its proof through the enclosing constructors. This recovers the displayed abbreviations from the simplified gate without specializing it.

## Why raw reflexivity is unnecessary

In the elementary parity-column model, evaluate distinct-label raw E(i,j) as actual object identity. Evaluate equal-label E(i,i) as saying that coordinate i holds object 0. The H2 witness exists even when both written names coincide. Symmetry, membership transport and the atomic vacuities all hold. The actual CADJ gate uses only E(1,4), so also holds. E(i,i) fails at assignments with a different object at i. This countermodel is compatible with the relative interpretation above because B is an equivalence relation regardless of the values of diagonal raw E atoms.

This is a finite paper adapter for the gate. The candidate-specific source enumeration and physical simulation still require their own bounded-history comparison. No assertion of a compiled native proof packet for the complete arithmetic transport is made here.


The released cadj216.tm uses x=3, y=2, z=1, t=0 and the same distinctness and fresh-probe checks. The native marked atom is E(0,2).

