# Bounded Boolean assembly for growing guards

27 November 2026. The Q reviewer checked this replacement on paper. It removes
the identified exponential truth-table step from the proposed functional
compiler architecture. It does not certify the full compiler or a machine.

Keep the source's exact ordered conjunction tree G_S, including its empty
True=I(F,F) and singleton-member conventions. Expand each binary conjunction
by the fixed source formula. Fix ordinary K/S/Peirce/EF proofs of conjunction
left projection, right projection, introduction, composition, and introduction
under one or two common implication antecedents. These have a bounded number
of schematic formula parameters, independent of S. The old truth-table
procedure may be used to derive these fixed finite templates once; it is not
used on an unbounded set of guard atoms.

To obtain every G_S->D_i, propagate the root implication through the conjunction
tree by its left/right projection template and composition. One identity at
the root and a fixed number of rows per tree edge suffice. Thus all leaf
projections together require O(|S|) template calls, retaining prior endpoints
by row reference. The empty case has the fixed True theorem; the singleton
case is identity.

To construct H->G_S from the closed theorems H->D_i, traverse that same exact
tree bottom-up and use common-antecedent conjunction introduction. This takes
O(|S|) template calls and preserves the original conjunction order. For empty S,
weaken the fixed True theorem by H. No associative or commutative rewrite is
inserted as an inference.

For source GEN, put H=G_(V without x) and D=D(X_x). The preceding constructions
give G_V->H and G_V->D. Build H->(D->G_V) leafwise: for i not equal to x, use
H->D_i and weakening under D; for i=x, use D->D and weaken under H. Combine
under the two common antecedents H,D, using a fixed binary template at each
conjunction node. From G_V->P and H->(D->G_V), fixed composition yields the
closed theorem H->(D->P). The source support proof supplies that neither
component of X_x is free in H. This is the same closed theorem consumed by
the source GEN construction. There is no deduction pass over |V| separate
open assumptions.

The VE(t) domain guards and child-domain projections use the same construction
with the indicated FV(t) subsets. Membership/ordering checks are bounded scans
of the original source label sets. All other local functional branches have
fixed argument arity: the operation graphs have arity at most two, and each
coordinate tuple has two components. Their propositional maps therefore use
only fixed Boolean templates. The final discharge loops over the coordinates
and reuses these projection/reassembly operations.

Call count and serialized size are distinct. A growing guard may occur in
O(|S|) emitted rows; accounting for its full repeated syntax gives a polynomial
bit bound, not a constant-size claim. Closed child derivations must remain
shared by prior-row reference. Reprinting all their rows or running the old
unbounded-atom truth-table generator would invalidate this replacement.
