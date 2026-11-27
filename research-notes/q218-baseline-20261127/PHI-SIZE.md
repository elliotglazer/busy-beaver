# Bounded raw-code recoding

27 November 2026. The Q reviewer checked the inequalities and scheduler below
on paper. This supplies the quantitative extension of FINITE-SUPPLIER-TRANSFER.
It transfers supplied old raw expressions/native proofs. It does not translate
arbitrary ordinary-Q proofs into the old native system and does not solve
blank search. Fixed loop/table graphs remain to be implemented literally.

## An explicit potential

Write |c| for binary bit length, |0|=0. In an old nonzero raw code
c=4*Cantor(a,b)+r, r in{0,1,2,3}, both old children are smaller than c.
For positive a,b, c>=8ab, hence |c|>=|a|+|b|+2. With one positive child,
|c|>=|child|+2. With two zero children, c is1,2 or3.

Set v(0)=1 and v(c)=4|c|-1 for c>0. These inequalities give

    v(c) >= 1+v(a)+v(b)       whenever c>0.

Consequently the full old raw-constructor tree, including recursive expansion
of every label operand, has at most max(1,4|c|-1) nodes. This bound counts zero
leaves too; the c=0 case is a one-node tree. No table through every integer
below c is needed.

Each positive child also has bit length at most floor(|c|/2), since
c>=2a^2 and c>=2b^2. Put n=|c|, x=|Phi(a)|, y=|Phi(b)|. Off the zero pair,
the new constructor's bit length is

    m=x+y+2|x+1|+2 <= 2x+y+6,

using |x+1|<=x/2+2 for natural x. Induction with x,y<=16(n/2)^2 gives
m<=12n^2+6<=16n^2 whenever the old pair is nonzero (then n>=3).
The cases c=0,1,2,3 are direct. Thus |Phi(c)|<=16|c|^2.

## Bounded scheduler

Use a breadth-first node array, initially containing only c. Process each
item once. Raw zero is a leaf. Otherwise put z=floor(raw/4) and compute the
old Cantor inverse by triangular binary search:

    lo=0, hi=z+1; T(w)=w(w+1)/2;
    while hi-lo>1:
      mid=floor((lo+hi)/2);
      if T(mid)<=z then lo=mid else hi=mid;
    b=z-T(lo); a=lo-b.

The invariant is T(lo)<=z<T(hi); it gives0<=b<=lo and the exact old pairing
orientation. The loop uses at most |z+1| iterations. Its arithmetic scratch
is bounded by a fixed polynomial in c+1, and no scan up to c occurs.

Append a,b and record their child IDs. The invariant

    processed_count + sum(v(pending_items)) <= v(root)

bounds both the number of items and the number of iterations. Children have
larger array IDs than parents. Process the completed array backwards, assigning
zero to a zero leaf and otherwise

    output = 4*P_new(output_childA,output_childB) + raw_mod4.

This is the Phi recursion in every raw operand position; a Q tag already has
body before binder in the raw pair. Formula/label roles are not guessed.

The array has O(n+1) rows, old fields have O(n+1) bits, and output fields have
O((n+1)^2) bits. The tables and bounded search scratch fit O((n+1)^3) bit
capacity. A fixed iteration of Omega_1, with a fixed padded input, supplies
the necessary top binary-power witness. Bounded induction constructs these
particular tables and verifies their local invariants. This is a resource-
bounded graph argument; no unrestricted exponentiation or unspecified
polynomial-time oracle is assumed.

## Supplied native proofs

For a valid old packed native proof, retain or recover its framing witness.
The old positive-last-row argument bounds its row count and field width by
O(bitlength(proof)). Apply the expression recoder to all formula/label fields,
retain metadata as metadata, replace each R8 by the fixed checked unguarded
derivation, and update premise indices. Expand finite template calls through
their fixed acyclic recipes. Their expansion factor is a fixed constant;
all new formula bit lengths and the complete proof bank remain polynomial
in the old supplied proof length. Repack once with an explicit power bound.

The head/MP/GEN invariant is the homomorphism argument in
FINITE-SUPPLIER-TRANSFER.md. Inequalities are preserved by injectivity except
the old R8 order guard, which is deliberately replaced. This supports a
B-total transfer of supplied native proofs once these fixed table/loop graphs
are bound to the proof-list interface. It leaves the new ordinary-Q compiler
and the deterministic blank-search coverage problem separate.
