# Coordinator review of the ordinary Q consistency construction

27 November 2026. This note accepts the source-level mathematical composition. Final release assembly and fresh-copy reproduction are recorded separately. No kernel-checked formalization is claimed.

## Accepted statement and scope

For the printed deterministic binary blank-tape table E with 105,611 working states, B = IΔ0+Ω1 proves ordinary Con_Ggamma(Q) if and only if E has no generic segmented-circuit halting diagram. The table SHA256 is 7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590. Its start state is 0; its terminal control 105611 is excluded from the working-state count. It has exactly 211,222 transitions, all single writes and left/right moves on a binary tape.

Ordinary consistency has not been replaced by cut-free, Herbrand, Horn-only or bounded-rank consistency. G_gamma checks an unrestricted first-order Hilbert proof of literal False from the usual seven Q axioms and the fixed equality/logical basis. Earlier proof lines may be shared. The gamma packing and whole-input consumption are explicit.

The halting arithmetization is different from the earlier full-written-history target. SH is a generic predicate for arbitrary finite binary tables. It names entire physical rows by two topological NAND circuits, checks the real blank initial row, every literal transition, exact complete joins, liveness, and the final halt. It does not recognize ordinary Q proofs or grant trusted resets. In the standard natural numbers this is conventional deterministic halting. EFA proves equivalence with full written histories. Under Cons(B), the dense enumerator does not admit the reverse history comparison in B. This result must not be cited as conventional full-history Busy Beaver independence over B.

## Proof dependency audit

The input manifest beside this note pins the mathematical sources reviewed by the coordinator. The proof has three substantive parts.

1. The exact ordinary G_gamma checker is lowered to finite binary RAM, to a 279-stack push/pop program, and to the literal table. Every supplied formula is an explicit tree. Interning does not admit an exponentially compressed input formula. Capture avoidance, shadowing, ordinary GEN, rigid arithmetic/equality heads, MP references and the final False guard match the reference. The independent source review accepts those cases and the compiler invariants.
2. A complete candidate phase has polynomial space and time in the candidate's bitlength, including malformed inputs, complete rejection cleanup, increment and return. With N=n+100, the displayed bounds are M=1000N² live stack bits, U=10^10 N^6 stack instructions, and P=100(U+1)(M+279+15+10)+8683 literal moves. Untrusted large fields are never loop counts without prior length guards. Shared nodes are charged to already printed occurrences. Bounded induction and a fixed number of smash iterations pay the local strings and traces.
3. Given an ordinary refutation p, bounded minimization chooses its least such code mu. One uniform circuit simulates a single candidate phase on a binary candidate index; it does not enumerate all preceding candidates. Minimality proves the local joins. Conversely, for any accepted diagram with arbitrary cuts, bounded maximization selects the last complete canonical row. B can replay that one polynomial phase. Rejection would create a later canonical row, while early termination would equate a live row with halt. The phase therefore yields an ordinary refutation.

There is no assumed efficient algorithm finding the least refutation and no assumed ability in B to materialize all preceding computation. The universal index checks in SH are bounded formulas, not a claim that checking the entire witness is polynomial time.

## Exact initialization and restart

The production convention is V for virgin blank and L(k) for a loaded candidate. A fixed 8683-step prefix takes V to L(0). The source paper's A(0)=V instead merges this prefix with candidate zero; for k>0 its A(k)=L(k). These are equivalent decompositions of the same physical run. The production circuit proof uses the separate prefix and mu+2 blocks.

Every L(k) includes control 20818, head -561, delimiter origin -559, binary candidate stack 0, 278 empty other stacks, header address 2471, and the 39 fixed loader ones from -615 through -577. All other exterior bits are zero. The two implementation issues found during development, predecessor-address residue and far-left loader debris, are included in this full invariant. A control-state hit alone is never accepted as a restart.

## Independent executable evidence

The coordinator checked the finite RAM call graph, acyclicity and branch labels. A fresh isolated replay of the generic circuit producer passed both real binary donor tables, all physical rows and joins, malformed-clock/header/debris tests, and the large-index construction. Its receipt distinguishes the large-index local diagnostic from a complete accepting diagram.

The coordinator's independent literal parser validated all 211,222 rows and their packed-action equality, then replayed the table directly from blank to complete L(1). The checkpoints are L(0) at step 8683 and L(1) at step 1,004,372,779. Both compare the entire nonzero tape and exact head/control against predetermined canonical definitions. The earlier 300-million-step stop was a resource limit and was subsequently resolved by the full replay.

The independent review additionally reconstructs the exact RAM, VM and all table actions and checks the initialization. A separate peer replay reaches L(4) after 6,342,414,455 literal moves, covering four rejections and binary carry. These finite checks support implementation fidelity. They cannot prove the universal arithmetic theorem by themselves. No genuine Q contradiction proof is asserted or needed as a fixture; test-only positive theorem prefixes leave the production final-False guard intact.

## Acceptance boundary

The local checker and physical phase assumptions of the generic theorem have been discharged at conventional paper-proof level for the exact table. The ordinary proof-predicate interface, generic-history theorem, and source-to-table proof all have explicit independent reviews. The open smaller-machine and full-history projects in the historical archive are not hypotheses of this construction.

The remaining release duties are mechanical packaging, final source/hash checks, PDF inspection, and private archival. Their receipts must accompany any completion claim. The proof is not Lean verified and no serialized B derivation is supplied.
