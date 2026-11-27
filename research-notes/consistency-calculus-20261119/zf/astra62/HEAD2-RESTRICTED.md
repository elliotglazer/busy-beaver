# Restricted equality witnesses

For a set S of ordered *numerical name pairs*, supply H2(h,d) only for (h,d) in S. Its direction is from h (the value sought) to d (the binder that supplies the witness).

## Exact obstruction to deriving omitted witnesses

Assume Con(ZF), take a model of ordinary ZF, and use standard membership, implication and genuine assignment-update quantification. Interpret the atom E(i,j) by actual equality of the assigned objects if (i,j) is in S and as false otherwise. Each retained H2 holds: choose the d-coordinate equal to the old h-coordinate, or keep it fixed when h=d. Each omitted H2 fails, since the corresponding atom remains false under every assignment update. H3 is E(h,d)→(M(a,h)→M(a,d)). H4 is M(h,d)→(E(h,a)→M(a,d)). In each case any true equality atom is actual equality, so both implications hold. No axiom substitutes into an equality atom. H1, H5, H6, rho8 and the inference rules are valid under this compositional semantics.

To check a raw gate for relation code a, translate its relation formula to the ordinary language by replacing only its E(i,j) atoms with (i,j) outside S by M(i,i). This uses a finite inspection of its syntax and preserves the truth value under every assignment. The free names remain a subset of the original free names, all strictly less than a. As in HEAD2-HEAD6.md pad this relation with a true closed antecedent and use an ordinary gate at a fresh large code a'. Alpha-convert its bound witness name to a, permissible for a≠d,h. The isolated equality vacuity implication is true under either of the two meanings of its equality atom because its binder differs from both argument names. The remainder uses only the translated relation and membership. Thus all allowed raw gates hold, including d=h; an input collision outputs true zero.

This directly separates every omitted instance. In particular neither star H2(r,d) nor H2(h,r) derives the old unrestricted family, for any fixed r. A syntactic inference chaining two anchor witnesses to E(h,d) would contradict this model. The separation alone cannot decide equiconsistency.

## Several restricted schemes have consistency provable in ZF

In the name-dependent numerical countervaluation from HEAD2-DELETION-OBSTRUCTION.md, replace empty equality by diagonal equality of the name numbers. H3/H4 then reduce to tautologies whenever their equality premise is true. The off-diagonal gate property M(h,a)=v(a) is unaffected, since evaluation still recurses to smaller codes. All diagonal H2(h,h) hold; code 1 stays false. The same argument covers any subset of diagonal witnesses.

There is also an incoming-star example. Fix r=2, so v(r)=v(U_0(0))=true. Set E(i,j) true when i=j or j=r. Keep v(M(i,j))=v(j) for i≠j, set v(M(i,i))=false unless i=r, and set v(M(r,r))=true. All guards and gates still satisfy the same propositional identity. To check E(i,r), the entire r column is true, giving H3. H4 requires the row for i to be bounded by the row for r coordinatewise: outside r, M(r,j)=v(j), and M(i,j) is v(j) or false; at r both rows are true. This also covers any fixed nonzero r whose value is forced true independently of the modified interpretation. Thus ZF proves consistency for H2(h,2), even supplemented by all diagonal witnesses. These candidates cannot yield the requested internal equivalence under Con(ZF).

## Limitation of identity-quantifier models

If U_i acts as identity everywhere, the exact guarded gate forces M(h,a)=v(a) whenever h≠a: the pointed conjunct gives v(a)→M(h,a), and the other conjunct gives its converse. This is necessary as well as sufficient. Let m_i denote M(i,i). For every true *non-diagonal* E(i,j), H3/H4 force v(i)≤v(j), m_i≤v(i), and v(j)≤m_j in the Boolean order. In particular no E(i,0) with i≠0 can be true, since v(0)=true and m_0=v(1)=false. Also E(0,1) would force v(0)≤v(1), impossible. Hence the opposite star H2(r,d) has no countervaluation in this specific identity-quantifier class: when r≠0 take d=0, and when r=0 take d=1. Incoming stars into r=0 or r=1 similarly defeat the identity-quantifier class. This is not an equiconsistency proof; no qualifying source optimization is inferred for these cases.
