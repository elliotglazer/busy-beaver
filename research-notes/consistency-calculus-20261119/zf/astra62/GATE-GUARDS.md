# What the two AX collision tests protect

AXSymbolicResult.actualResult in the pinned emitter gives the full numeric expression before its two tests. With A the relation formula code, the first two conjuncts of its formula in a structure where code 1 is false are

    (h = d) → ∀A (h = d)
    (h ∈ d) → ∀A (h ∈ d).

Here ∀A binds the variable whose name is the natural number A. This follows directly by decoding the outer shape (((E → ((M → ∀A ...))) → false)), where the E and M in the argument are themselves the displayed implication formulas. More explicitly the root is ¬(E → (M → ∀A K)); hence E and M follow classically. The remaining conjunct is ∃A ¬K.

Dropping the A≠d check admits A=d and h different. In any set model of ZF assign the two names h,d the same object. The antecedent of E holds. Choose a second object for the bound variable d=A. The consequent fails. Dropping only A≠h has the symmetric counterassignment. The arithmetic contents of formula A never enter the counterexample. It works for any two distinct elements in an irreflexive membership structure and with the other numeric guard still enforced.

A possible arithmetic replacement chooses a logical theorem L containing A,d,h as subcodes, for example head1Code(A,d,h), and pads the relation to P=impCode(L,A). Since allCode adds two and the Cantor pair dominates each argument, L exceeds each input and P exceeds L. In every set model P and A define the same relation. Taking P as the binder would allow both comparisons to be removed at the producer. The resulting gate supplies the two displayed binding axioms only for names P tied to d,h. The old proof translator expects them for arbitrary distinct binder names. In particular, choosing a new P separately for each atomic formula does not supply a single binder for a proof under a common quantifier. This is an outstanding calculus obligation, not a preserved proof translation.

Another syntactic replacement guards the gate by ¬∀A(A=d) and ¬∀A(A=h). Each test is false upon the corresponding name collision, and true for distinct names in any structure with at least two elements. In a singleton structure both are always false, including for distinct names. The one-element structure with empty membership satisfies every conditional gate produced in this manner and all the original six logical heads and rho8. All code-1 instances are false there. It gives a finite, ZF-definable soundness invariant under MP and GEN. Therefore ZF proves consistency of this guarded calculus, which prevents the desired internal equivalence assuming consistency of ZF. At least a separate nontriviality axiom or a different guard would be required.
