# Independent review of the predecessor-counterexample PA basis

19 November 2026. Root review of astra62_pa's new proposal. This establishes the mathematical quantifier and induction reductions below, conditional on the explicitly stated typed syntax and proof-translation contracts. It is not acceptance of a complete implemented checker or a literal machine. No state count follows.

## Exact proposed replacement

Keep classical implication and false, arithmetic constants 0,S,+,times, equality, typed SK application and explicit contextual SK conversion. Quantify only over natural numbers. Add a fixed constant d:(n->o)->n. Schema substitutions range only over declared metavariables; fixed symbols cannot be replaced. For every well-typed ground predicate P:n->o and term x:n, use

    D0(P):   P(0) -> P(d(P))
    D1(P,x): P(0) -> (P(S(d(P))) -> P(x)).

Define A(P) as the classical conjunction P(0) and P(S(d(P))). Conjunction may be expanded using only implication and false. It is not a new primitive, axiom or oracle. All predicates below may contain arbitrary finite parameters and nested occurrences of d. Bracket abstraction is a metalevel algorithm emitting SK terms with finite conversion certificates.

## Each replacement schema is an ordinary PA theorem

For an arithmetic formula phi(x,z), define d_phi(z) to be zero when there is no counterexample or phi(0,z) fails. Otherwise it is the predecessor of the least counterexample. PA proves existence and uniqueness by its least-number principle for phi and predecessor existence for positive natural numbers.

For D0, suppose phi(0,z). If there is no counterexample, phi(d_phi,z) follows immediately. If m is the least counterexample, then m>0 and d_phi+1=m. Thus d_phi<m, so phi(d_phi,z) by minimality.

For D1, suppose phi(0,z) and phi(S(d_phi),z). If a counterexample existed, its least value m would be positive and equal S(d_phi), contradicting the second assumption. Hence phi(x,z) for arbitrary x.

This also proves in PA that A(phi) is equivalent to forall x phi(x,z). Nested d definitions are introduced from the inside out as finite conservative definitional extensions and eliminated from the resulting finite derivation. This argument concerns the particular formula represented in each occurrence; it does not assume a uniform truth predicate for PA formulas.

## Universal instantiation

From A(P), propositional logic gives P(0) and P(S(d(P))). D1(P,t) and two applications of modus ponens give P(t), for any ground natural term t. Thus A(P)->P(t) has a fixed proof template. Conversions identify a bracket-abstracted P applied to t with the capture-free substitution in its body.

## Generalization without an additional universal constructor

Suppose the ordinary derivation establishes phi(x) from the closed PA axioms. The translation invariant must be uniform in a ground assignment rho of the free arithmetic variables. Let P be the SK abstraction translating phi with all parameters supplied by rho except x.

Recursively translate the preceding derivation twice, once with x assigned0 and once with x assigned S(d(P)). The resulting conclusions reduce by explicit bracket-abstraction conversions to P(0) and P(S(d(P))). Classical conjunction introduction gives A(P). No object-level premise has been assumed and then improperly generalized. For source derivations with contexts, the usual eigenvariable condition is necessary and the same ground assignment must leave the translated context unchanged; a compiler may instead restrict its input to ordinary closed-theory Hilbert derivations.

Duplicating earlier derivations can increase output size. This is a primitive-recursive construction on the finite source proof tree, which PA can justify; it is not a feasibility claim in the weaker Q metatheory.

## Full induction, including parameters

Let R be the bracket abstraction of P(x)->P(S(x)). Assume P(0) and A(R). Instantiation of A(R) at d(P) gives

    P(d(P)) -> P(S(d(P))).

D0(P) supplies P(d(P)); modus ponens supplies P(S(d(P))). Together with the assumed P(0), this is A(P). Discharging the two propositional assumptions yields exactly

    P(0) -> (A(R) -> A(P)).

This is full induction for every represented arithmetic predicate, not just quantifier-free induction. Parameters were held fixed in P; nested quantifiers are translated recursively through A. There is no SK term for R inside a primitive induction axiom emitter because induction is now a derived theorem. The general ordinary-proof compiler must still emit its bracket abstractions and conversion steps.

## Removing the primitive equality-reflexivity row

Retain the equality-substitution schema

    eq(a,b) -> (C(a) -> C(b))

and the arithmetic axiom eq(add(x,0),x). Instantiate substitution with a=add(x,0), b=x and C(z)=eq(z,x). Its premise C(a), after bracket conversions, is precisely the same add-zero theorem. Applying modus ponens twice yields eq(x,x). This works for every ground natural term x and does not presuppose symmetry, reflexivity or a semantic equality rule. Its template is uniform.

## Precise acceptance boundary

The preceding deductions and their PA interpretations pass root mathematical review. They justify replacing the old separate all-elimination, choice-generalization and induction schemas by D0,D1, and deriving equality reflexivity, in a correctly typed system with the stipulated proof compiler.

They do not yet establish a complete internally verified checker. Remaining obligations include:

1. Type-erasure coherence for cross-line modus ponens and conversion, or explicit consistent annotations.
2. An exact new fixed-symbol-safe checker, including the revised d signature and basis.
3. The uniform ordinary-proof compiler and reverse normalized reading, including proof-checking bounds and elimination of each finite d definition.
4. Measured source construction for all retained axioms and all proof commands, followed by literal binary allocation, complete runtime simulation and blank startup.

The type-erasure question is separable from these two new rules. At base types, a unique untyped beta normal form together with the fixed signatures appears to determine the first-order reading: residual functional arguments arise at the fixed d signature. That observation needs a complete normalization/coherence proof before acceptance of the implementation. This note does not silently discharge it.

The old checker at pa/sk_pa_calculus.py is unsound because it permits changing fixed symbols during schema substitution. The independently replayed two-command falsity proof is recorded in sk-fixed-symbol-exploit-independent.json. Its source remains preserved and must not be used as an accepted proof engine. The PA196 baseline is separate and unaffected.
