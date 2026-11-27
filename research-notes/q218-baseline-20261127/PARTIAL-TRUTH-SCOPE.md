# Partial truth certificates: precise obstruction and remaining route

27 November 2026. This records the completed semantic check before the machine-encoding audit took priority. It does not exclude arbitrary unary detectors or root-only finite-consistency certificates.

## A literal finite Q model is not a candidate

Two Q axioms already rule out every nonempty finite ordinary first-order structure: successor is injective, and zero is outside its image. A total injection from a finite domain to itself is surjective. Thus a verifier requiring a literal finite model of all Q axioms will reject every proposed model, including in the standard consistent situation.

A partial structure, layered domains or an abstract relational frame may avoid this contradiction. Such an object then needs its own soundness theorem for the exact ordinary proof rules. It is not an ordinary finite Q model.

## Arbitrary formulas occur in short valid proofs

For every closed arithmetic formula A, these are five valid Hilbert rows:

1. A -> ((A -> A) -> A).                         K
2. A -> (A -> A).                                K
3. [A -> ((A -> A) -> A)] ->
      ([A -> (A -> A)] -> (A -> A)).             S
4. [A -> (A -> A)] -> (A -> A).                  MP 1,3
5. A -> A.                                      MP 2,4

The five displayed formulas contain 23 copies of A and 18 implication nodes. Their combined node count is at most 41 times the node count of A. The complete explicit proof therefore has size O(|A|), including binary variable names already present in A. No nonlogical Q axiom, generalization or substitution rule is needed.

Consequently a purported semantic procedure for every ordinary valid proof cannot assume that its subformulas are simple merely because its conclusion is easy.

## Full Q-compatible truth selection is not computable

Suppose a total computable procedure, applied to the preceding canonical proof, returns a bit f(A) that agrees with A's truth in some model of Q. The chosen model may depend on A. Then f(A)=1 whenever Q proves A, and f(A)=0 whenever Q proves not A.

Numeralwise representability in Q supplies a formula R(z) for the recursive predicate f(z)=0. For every standard numeral n, Q proves R(n) or not R(n) according to the actual output. Apply the diagonal lemma to obtain a sentence psi with

    Q proves psi iff R(code(psi)).

If f(psi)=0, Q proves psi, so every Q model makes psi true, contradicting the returned bit. If f(psi)=1, Q proves not psi, giving the opposite contradiction. Thus the required full truth selector does not exist. Equivalently, the two sets of Q-theorems and Q-refutable sentences cannot be separated recursively.

This is an unconditional computability obstruction to the stated selector. It is not merely a conjectured circuit lower bound.

## Even the Boolean-guarded fragment is expensive

Translate a quantified Boolean formula Theta to arithmetic by sending an atom x to x=S0 and using

    G(x) := (x=0 or x=S0),
    forall x B  ->  forall x (G(x) -> B*),
    exists x B  ->  exists x (G(x) and B*).

Boolean connectives are unchanged. With their fixed implication/False expansions, each quantified body occurs once, so the translation is linear in the explicit source size.

Every Q model has distinct 0 and S0. All guarded quantifiers therefore range over precisely two values, and the translated sentence has exactly Theta's Boolean truth value in every Q model.

Thus a uniform polynomial-time full semantic generator for the canonical five-row proofs would decide TQBF in polynomial time. This implies P=PSPACE. Polynomial-size nonuniform universal truth circuits would instead imply PSPACE subset P/poly. Neither conclusion is asserted to be false here; they state the strength of those proposed constructions.

The PSPACE-completeness dependency is Stockmeyer and Meyer, Word Problems Requiring Exponential Time, Theorem 4.3:
https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf

A literal table containing a truth entry for every Boolean assignment to k free variables already has 2^k entries. Explicit formulas with k binary-indexed variables have O(k log k) bits, so this table is superpolynomial in their syntax size. This counting observation does not apply to compressed or partial certificates.

## What these arguments do not exclude

An ordinary proof checker never needs to evaluate every subformula. In particular it can validate A->A while treating A as an opaque propositional atom.

The no-go does not apply to:

* certificates proving only the final bounded-consistency statement;
* partial assignments that leave quantified formulas opaque;
* certificates whose soundness is only promised for purported refutations;
* finite abstract frames satisfying only a paid set of modal/quantifier constraints;
* propositional refutations of the bounded ordinary-proof verifier circuit.

The earlier modal-cover lane uses paid quantifier constraints and opaque atoms; it does not claim the full truth selector excluded here. Its outstanding coverage condition is unchanged.

For a unary certificate of finite Con_Q(n), build the polynomial-size circuit which checks a proposed n-bit ordinary proof. Constructing that circuit is feasible. Producing and verifying a polynomial-size certificate that it has no accepting input is the remaining substantive task. This one fixed family is not shown SAT-hard by the QBF reduction above. In the standard model every member is unsatisfiable, so generic SAT hardness must not be inferred just from its circuit format.

No root-only certificate family with the required B-verified generation/soundness has been produced in this pass.

## Checkable evidence and review

check_partial_truth_barrier.js tests the implication/False translation and the five Hilbert rows. Its fresh run passed 2,122 QBF cases, 6,366 guarded-semantics comparisons over domains of sizes 2,3,5, and 2,122 identity-proof replays. It also checked all 50,069 successor functions on finite domains of sizes 1 through 6 against injectivity and exclusion of zero. The general arguments above do not depend on these finite tests.

The script uses a small independent symbolic Hilbert checker; it is not a serialized packet for the campaign's exact G verifier, and no such claim is made.

The independent reviewer accepted the five-row reduction, guarded-QBF argument, and the stronger diagonal selector obstruction in messages, while explicitly requiring the scope limitations recorded above. A file-bound review may be added separately.
