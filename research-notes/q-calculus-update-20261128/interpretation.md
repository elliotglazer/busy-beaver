# Interpreting ordinary adjunctive set theory in complemented adjunction

Write M(t,x) for t in column x. Assume ordinary equality, classical first-order logic, an element c with not M(c,c), and

    forall x y exists z forall t (M(t,z) iff (M(t,x) implies t=y)).

Write C_y(x) for any such witness. All equations below concern columns, so the notation can be expanded into existential quantifiers without any uniqueness axiom.

Take D(x) to mean M(c,x). D is inhabited since C_c(c) contains c. Fix s in D. Quantifiers range over D, interpreted equality is equality, and t belongs to x when M(t,x) and M(t,s) have different truth values. The seed s gives the empty set. For x,y in D, we have y different from c. Column C_y(C_y(x)) agrees with x away from y and contains y. Column C_c(C_y(x)) agrees with x away from y,c, omits y, and contains c. Since x contains c, these two constructions preserve D and both agree with x everywhere except possibly at y. If M(y,s) is false choose the first construction. If it is true choose the second. The resulting interpreted column is exactly x with y adjoined. These are fixed first-order proofs for each parameter choice. Existentially discharge the two parameters after translating any closed refutation. This translates ordinary quantified proofs of adjunctive set theory, including cuts; compose with the ordinary Q interpretation in that theory.

## An elementary model for global irreflexivity

On naturals, let a column descriptor specify a parity class and the finite set of bit positions at which to flip it. Write a column index as x = 2 J(d,k)+p, where J is Cantor pairing, p is its parity and d encodes its descriptor. Define M(t,x) by the descriptor at x, with its bit at t=x forcibly cleared. Changing this one bit still gives a parity class modified at finitely many places. The resulting membership is globally irreflexive.

For supplied x,y, form a descriptor for the complement of column x with y inserted. Complementing swaps the base parity and preserves the finite flip mask. Forcing a bit uses the elementary operation of setting or clearing one mask position. Choose p opposite the new base parity and k greater than every flipped position and greater than 1. Then z = 2 J(d,k)+p exceeds every flipped position and its descriptor excludes z by parity. The forced clearing at z has no effect. This realizes the required column. The arithmetic constructions use bounded decoding, powers of two, and a fixed number of compositions. They can be verified in EFA. This constructs an ordinary model of the theory; native proof soundness still requires an appropriate logic interface.

## Direct ordinary adjunction

For a globally irreflexive structure satisfying only ordinary adjunction, fix s and relativize to D(x) defined by column(s) being included in column(x). This domain contains s. Any x in D is absent from column(s), since otherwise M(x,x) follows by inclusion. Thus s is empty on the interpreted domain. Every ordinary adjunction of x in D with y in D again lies in D, since no member of x is lost. This interprets both AS laws with literal membership and equality, without a separate empty-set axiom.
