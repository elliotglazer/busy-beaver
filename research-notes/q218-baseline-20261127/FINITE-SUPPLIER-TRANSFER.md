# Finite old-to-new supplier transfer

27 November 2026. This gives an effective finite proof transfer, plus a
checked13-row derived schema. It does not claim a polynomial B theorem for
recoding arbitrary growing old proof inputs, or a completed identification
of the34 retained supplier roots.

## Homomorphism on all raw codes

Use the old Cantor pairing, and the replacement raw pairing from
DOMINANT-SYNTAX.md. Define Phi(0)=0. For n>0, let (s,t) be the old Cantor inverse
of floor(n/4). According to the residue of n modulo4, set Phi(n) to:

    0: I_new(Phi(s),Phi(t))
    1: R_new(Phi(s),Phi(t))
    2: Q_new(Phi(t),Phi(s))
    3: E_new(Phi(s),Phi(t)).

All old children are smaller than positive n. The recursion is finite. It
applies in EVERY operand position, including object labels and computed
binder labels. It is not merely a traversal that leaves old labels unchanged.
The old zero-pair aliases are preserved, and Phi(1)=1, Phi(2)=2, Phi(3)=3.

Constructor injectivity and distinct residues prove Phi injective by induction:
a nonzero old code cannot map to zero; matching nonzero images have matching
tags and matching child images, which recover matching old children. Hence
all I/Q/R/E expressions commute with Phi, and every disequality is preserved.

Order is not preserved. For example, old4<8, while Phi(4)=84>28=Phi(8).
The following derived lemma removes precisely that issue.

## Unguarded R8 in13 rows

Put f=((c->u)->a), g=(a->c), h=((c->u)->c), r=(b->c).
Composition gives f->(g->h); Peirce(c,u) gives h->c; K gives c->r.
Compose the latter two, lift h->r through antecedent g, and compose once
more through f. The result is f->(g->r), exactly R8, without any u<=a premise.

unguarded-r8.json contains the actual13 rows and25 constructor DAG nodes,
using only guard-free composition, exchange, Peirce, K and MP. Appending this
lemma to the newly replayed L99 passes100 templates and6136 rows. It adds no
primitive axiom: the existing guarded R8 remains the kernel head, and this
is a derived unguarded schema.

## Transforming a fixed old proof

Take an actual old Q218 native AX/MP/GEN derivation. Recode all formula and
object-parameter fields by Phi, keeping metadata tags and premise indices
as metadata. Reconstruct indices after expanding inserted derivations.
Heads1-7 commute with Phi. Exact Q218 TEM head8 also commutes: its computed
E(a,b) and R(a,b) binders are recoded along with every other label, and its
two inequalities survive injectivity. MP and GEN commute. Replace EVERY
head9 R8 row by the13-row derived schema, so old numeric order guards need
not transfer. Expand the finite library CALL recipes into actual native
rows if an AX/MP/GEN packet is requested. Recompute its packing width.

This constructs a finite new proof of Phi(F) from every fixed old proof of F.
In particular Phi(1)=1 preserves the native contradiction endpoint. No old
GATE is admitted as a primitive in this statement; use the exact old Q218
source or its separately paid Q219-to-Q218 adapter.

## Aligning the fixed supplier endpoints

Choose one literal old probe q0 fresh for the34 canonical supplier endpoints
and their stated finite source reserves. Use the actual accepted old source
derivations at that input; do not replace their identification by the assertion
that some supplier exists. The recoded positive R-only endpoint has the same
constructor shape and binding incidence as the old one, with every label
injectively renamed by Phi.

Where the pinned supplier has only a=1 free, Phi fixes that free label.
The new Alpha/Norm construction can then align the recoded bound names and
probe with the exact new canonical fresh-probe endpoint.

If a particular root has additional free labels, pay that step explicitly:
universally close every free object label of the recoded closed theorem,
alpha-freshen the resulting prefix and all local binders, then legally
instantiate to the intended canonical free labels. Finally align the bound
names by Alpha/Norm. Free-label changes are NOT called alpha equivalence.
The intended finite free-label correspondence and actual endpoint skeleton
must be checked for that root.

This isolates supplier rebinding to fixed source derivations and explicit
endpoint maps. It avoids inheriting a dynamic Choose(Env(q),...) packet
search from the old PR definition. It does not by itself supply the bounded
ordinary-Q compiler scheduler, its reverse consistency bridge, a physical
table, or polynomial blank-search coverage.

