# Combining the two descent rows

19 November2026. Root proposed and astra62_pa independently checked the following further reduction of the paper-verified PA calculus. Pricing and literal machine construction remain separate.

Replace D0 and D1 by the single schema

    R(P,x): P(0) -> ((P(dP) -> P(S(dP))) -> P(x)).

The predecessor-counterexample interpretation validates it in PA. If P(0) and the local step hold while P has a counterexample, its least counterexample is positive. Its predecessor dP satisfies P, while S(dP) fails P, contradicting that local step. Hence every x satisfies P. Parameters and nested d are treated by the same graph interpretation and substitution proof already reviewed.

Conversely write A=P(dP), B=P(S(dP)). The instance R(P,dP), under P(0), gives (A->B)->A. Classical Peirce yields A, establishing D0. From B the propositional K theorem gives A->B, and R(P,x) then gives P(x), establishing D1. The existing classical propositional basis proves both templates. No new logical rule is added.

Full induction can also be compiled directly: instantiate the translated universal step predicate at dP to derive A->B, then use R(P,S(dP)) and P(0) to obtain B. Together with P(0), this is the existing encoding of universal P. Use the actual translated step predicate, as required by pa-ground-substitution-review.md.

Thus the exact abstract eleven-row system retains the paper-level PA-internal ordinary-consistency comparison. It has one fewer emitted row, but no state saving is claimed before complete pricing. The three schema variables available to the emitter still suffice.
