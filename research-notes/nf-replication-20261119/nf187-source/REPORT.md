# NF source experiments

Q190 remains open in the separate consistency campaign.

The ordinary NF192 sites and literal table reconstructed in this directory match both upstream SHA-256 pins. The first source instruction is CD 8 at 00000. Its unique odd-address decrement occurs at pc 2999, path 10101100111, register 5. The physical gate is k:302 on symbol 1.

The conditional ordinary fixed-point tester in TESTER-FOLD.md costs 375 structured-code leaves versus 697. The balanced replacement has 2,767 source instructions. Its generic literal table has 358 working states. Every arithmetic/control phase and 66,408 full tape fixtures passed. The first improved literal has 265 states. Keeping original row order and preserving preceding/succeeding instruction subtrees reduced that to 211, with all 66,552 fixtures passing. Local register-variable swaps in the original nine-row source furnish a separate 198-state table; all 74,136 full frames passed. Root independently optimized several of these layouts further. The finite runs support the hardware comparison; no claim of a rebuilt unbounded Lean theorem follows from those runs.

test_emitter.py compares the absolute decoded graph of every macro in the eight-row AX block with an independent structured-code compilation. It steps the new guard and restore instructions directly and accelerates pre-existing arithmetic blocks using their proved stack contracts. Its 512 runs check every output formula against independent arithmetic definitions, retain both older stack sentinel patterns and verify the restored registers and unread input tail.

## An independent congruence schema

Write E(x,y) for equality, and f x for application. For three arbitrary natural codes f,x,y emit the following one-schema family:

* If x<y, emit E(x,y) implies E(f x,f y).
* Otherwise emit E(x,y) implies E(x f,y f).

Either output follows from the corresponding old congruence and symmetry. Reflexivity and symmetry use only K, Euclidean equality, and the propositional rows. E((K t)0,t) holds by K, so Euclidean applied twice to this same fact gives E(t,t). From E(x,y) and E(x,x) Euclidean gives E(y,x). For x≠y instantiate in both orders, and discharge the premise after applying symmetry to the assumption and to the result where required. For x=y both congruence conclusions are reflexive already. Consequently every original congruence is recovered. The order direction refers only to the external numerical order on syntax codes. No ordering principle in NF is involved. This proof is at the specified numerical-calculus level; a measured three-register comparator and a competitively priced literal layout are pending.

## Scalar-free Counting donor

The phase-valid 189-state construction and its scalar-free ordinary-NF bridge are attributed to the other agents. The count-donor experiments use that physical table as a donor. The 196-state tester fold uses the free third parameter c, leaves K last, and retains the earlier accessible batch used by the Counting dispatcher to recover K. A separate family retains some of the original scalar row's postfix macros to emit a constant theorem in its place. Code 0 follows from the all-zero logical axiom. Code 1 is E(0,0), hence follows by K and Euclidean; code 2 is imp(1,0), hence follows from theorem 0. No scalar claim survives. This preserves the original ten-row stack length. Twenty-seven address layouts passed register-graph checks, the smallest tested full phase graph had 190 states. Another family skips three disjoint blocks of the original scalar program. Its active program-counter set is checked closed under all successors, including both outcomes of each decrement. Exact phase coverage on that invariant is essential.

The exact shorter-congruence derivation is in FIXED-ARGUMENT.md. It retains all quantified numerical substitutions and proves equality of the entire deductive closures. The saturated K schema can remain last in the Counting dispatcher since all positive final arguments suffice. The PA agent handles its independent audit and literal pricing.

The 189-state scalar-free donor also admits a three-instruction change realizing precisely the ordinary abstraction. The original native prefix computes ((3 q) q). Removing its three initial incTop instructions instead leaves ((q q) q)=3, so the resulting B term is exactly the ordinary one. All unaffected source successors pass a relocation check. The 3,173-site drop3 layout in count-donor produced a new 189-state phase-valid binary table. This establishes a second ordinary 189 candidate; the shared target remains 187.

The signed first AX is safe for the finite register analysis in count-donor/abstract_regs.py: R0 is always treated as entirely opaque, including after CI0, and any CD0 is permitted to take either successor. The separate initial-source certificate excludes a CD0 on the negative signed counter before it first increases to zero. On the ordinary 189 source, the interval and disjunctive analyses each exclude addresses 570, 571, 2629 and 2630; they also fix the two preceding CD1 outcomes to zero and the paired decrement at 747 to positive. The proof uses transfer closure from the exact first-AX snapshot. The four-address omission gives no strict one-transition saving from the existing 189 donor in a phase-valid greedy trim.
