# Canonically symmetric equality costs240 states in this attempt

19 November 2026. A complete source and literal transition table were produced.
The table has240 working states and passes decoder-prefix checks. It is larger
than Q218. Full runtime, blank startup and the required B-internal ordinary
Q consistency equivalence have not been proved for it.

## Exact coding and the unused codes

Keep I, R, Q and falsity unchanged. Replace the equality constructor by

    E_s(a,b) = 4 Cantor(min(a,b),max(a,b)) + 3.

Consequently E_s(a,b) and E_s(b,a) are literally the same natural number.
SYM(a,b) is therefore the identity formula A->A, already supplied by rho8.
The original H5 witness and the original-point CADJ formula can be retained.
The ordinary six-head/SYM neighborhood adapter now obtains its symmetry
instances from propositional identity, rather than an extra emitted schema.

Not every number congruent to3 modulo4 is in the new constructor's range.
If n=4 Cantor(a,b)+3 with a<=b, interpret n as the equality atom for the
unordered pair {a,b}. If a>b, interpret n as a designated junk atom with
constant false value. These numbers are not silently identified with their
sorted counterparts. Every number still has a definite recursive semantics.
The tagged I and Q cases recurse only into strictly smaller relevant code
components, with the pre-existing truth-code0 case retained.

The search may pass a junk number as an arbitrary formula parameter to a
logical head. This is harmless for ordinary soundness: the propositional and
quantifier axioms hold for a constantly false formula too. The source never
emits a noncanonical equality as an E-constructor result. H3,H4,H5 and EqVac
use E_s, so their ordinary interpretation is equality. This does not assert
that all natural-number formulas are canonical named first-order syntax.

For lower proof interpretation, use only canonical E_s atoms. The existing
finite symmetry-dependent proof recipes can replace every SYM leaf by the
identity derivation at the same E_s code. I/R/Q constructors and their rho8
order bounds are unchanged. Also E_s(a,b)>a,b; its residue3 remains distinct
from the residue1 membership code used for the other CADJ binder. Thus the
numeric freshness argument survives. A fully arithmetized conversion of all
ordinary proof representations in B is not claimed merely from these facts.
The literal-computation bridge remains an independent obligation.

## Actual arithmetic constructor

The old E macro has30 primitive source instructions. Its first11 pop the
top Cantor-stack item, leaving r1=b, r6=a, r7=0, with the old stack tail in
r2. The new macro inserts the following12-instruction sorting routine before
the unchanged pair/times4 suffix and three increments.

Decrease r1 and r6 together, increasing r7 once for each matched pair. If r6
is already zero after decreasing r1, restore that unmatched decrement of r1
and exit the comparison loop. If r1 is zero first, exit normally. At exit:

- If b<=a, r1=0, r6=a-b, r7=b.
- If a<b, r1=b-a, r6=0, r7=a.

Drain r6 into r1. Then drain r7, increasing both r6 and r1 for every unit.
The final values are r6=min(a,b), r1=max(a,b), r7=0. All other registers
remain unchanged. Each loop decreases the explicitly named natural register,
so this is an all-natural conventional source argument. The original pairing
suffix consequently computes exactly4 Cantor(min(a,b),max(a,b))+3.

The generator additionally executed243 cases covering a,b in0..8 and stack
tails0,1,3, with nonzero unrelated registers. Every case preserves those
registers and pops precisely one stack item. The largest tested execution
used2,443 primitive steps. This finite test supports the written invariant;
it is not itself the all-natural proof or a binary-runtime check.

## Complete source and measured table

All10 equality-constructor calls in the six heads and CADJ bundle use the
new42-instruction macro. The explicit SYM formula is absent. The entire
source has4,631 instructions and219 distinct tree nodes. This count includes
the constructor occurrences used to compute numeric binder labels, not only
the point predicate. The657 instructions outside the changed emitter and
their appropriately shifted control-flow edges remain unchanged.

The first layout had no allowed donor action for a right-edge CI6 instruction.
Its preserved source is symmetric-e-minmax-attempt1.sites.json. Swapping the
two commuting increments in the restoration loop put CI6 on a supported left
edge. The final complete source has SHA256
919e4355e4e07c9ff64cd304c7a36f99b1e1d344cf9493ce738162de085a2961.

The final bounded allocator produced PREFIX_PASS with240 reachable control
states,480 rows, native start74 and halt254. The table is in
symmetric-e-minmax-allocation2/candidate.native.tm. Its count is22 states
above Q218, despite having fewer expanded source instructions than Q218.
Source-DAG and physical sharing costs therefore outweigh deletion of SYM in
this implementation. This is not a lower bound on other unordered-pair
encodings or compilers.

The bounded round stops here. No additional non-improving runtime search is
justified. probe_symmetric_e.py reproduces the constructor tests and full
source generation; symmetric-e-minmax-price.json records the constructor
metrics and all emitter spans. symmetric-e-minmax-receipt.json records the
independently counted table and its actual hash.
