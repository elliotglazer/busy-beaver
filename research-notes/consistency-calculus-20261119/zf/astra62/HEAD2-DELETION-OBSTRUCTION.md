# Dropping H2 yields a calculus whose consistency ZF proves

Let C-minus be the exact ZF207 calculus with every H2 equality-witness instance removed. Keep truth, the other five heads, dominated rho8, all of the original guarded pointed gates, generalization and modus ponens. ZF proves that no C-minus derivation concludes numerical code 1. This rules out the requested ZF-internal equivalence between C-minus refutation and ordinary ZF inconsistency, assuming ZF is consistent.

## A numerical Boolean valuation

Define v by strong recursion on natural codes, using the four pinned tagged Cantor constructors in NumericSemantics.lean.

* v(0)=true. At a positive implication code I(p,q), use ordinary material implication of v(p) and v(q). The special code I(0,0)=0 also satisfies the implication clause.
* v(U_i(p))=v(p) for every binder i.
* v(E(i,j))=false for every equality atom.
* v(M(i,j)) is the conjunction of i≠j and v(j).

All consulted codes are strictly smaller. In particular j≤cantor(i,j)<4cantor(i,j)+1. The only exceptional zero/zero case in the implication constructor was specified explicitly. The recursion is independent of any set model or consistency premise. Formula 1 is the atom M(0,0), so v(1)=false. Since v is an arithmetic recursion on a finite initial segment for each input, its existence, defining equations and the following proof induction can all be carried out in ZF.

H1 becomes p→((p→q)→q), H5 becomes h→h, H6 becomes (¬¬h)→h. H3 has a false equality premise and H4 has a false inner equality premise. Rho8 is a classical tautology without its numerical dominance restriction: if its conclusion is false then h=false, a=true and d=false, which makes (h→v)→d false. MP preserves truth and every generalization preserves the input value. H2 is false under this valuation because it asserts ¬U_d(¬E(h,d)).

## The pointed gate, including coinciding d and h

If the numerical guard a≠d and a≠h fails, the emitted gate is truth code zero. Otherwise put A=v(a), X=v(M(h,a)), and L=(v(M(a,d))→v(M(a,h))). The vacuity implications E(h,d)→U_a E(h,d) and M(h,d)→U_a M(h,d) are both true. The actual AXSymbolicResult gate after replacing the remaining binders by the identity and code 1 by false reduces to

    (X → (A ∧ (L → (A → (A ∧ X))))) ∧ (A → X).

To see this directly, the innermost two implications (A→(X→false))→false give A∧X. The two subsequent doubly negated implications give the first displayed conjunct, while the pointed last clause gives the second. Since h≠a, the definition of membership gives X=A. Substitution yields true for either A, with L arbitrary. No condition on d=h is needed. The independent symbolic parser in head2_model.py expands the pinned emitter's actual arithmetic expression before evaluating all legal name/value classes. Its output preserves the fully parenthesized expression in head2-delete-gate.json.

Consequently every C-minus derivation ends in a v-true formula, by induction on the coded proof. An honest enumerator for C-minus cannot halt on a refutation. A ZF-internal proof that such halting is equivalent to ordinary ZF inconsistency would yield a ZF proof of Con(ZF), contrary to the second incompleteness theorem if ZF is consistent.

## Where the equality-free quotient loses its premise

The pinned CodeBridge.CodeGate requires a single genuine binary membership relation on a common domain and quantification over assignment updates in that domain. Here all quantifiers act as identity, but a membership atom M(i,j) consults the numerical *name* j and its decoded truth value; it is not an application of a common extensional binary relation on a singleton first-order domain. This is permitted by C-minus. It permits a different membership column for each relation code a. The guarded gate tests that column only at names h different from a. The false diagonal keeps v(1) false while the off-diagonal pointed inclusion X=A supplies every gate. An equality-free consequent of an actual first-order model cannot extract such a model merely from propositional proof consistency after H2 is deleted.
