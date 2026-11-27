# ZF source and decoder continuation

The retained machine is still ZF207. This continuation produced no table with at most206 states that is eligible for the full runtime and startup acceptance checks. It did recover a useful exact interface for changing the axiom emitter.

The pinned ZF209 source references at parent review/zf-emitter-reference are from jamesyc/BusyBeaver commit8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0. ZF207 retains the same4,341-instruction source. AXArithmetic.lean gives305 macro operations, and ModelNativeAXBindings0..6.lean give every exact source interval. The intake checker confirms that every occurrence of each macro matches the same primitive instruction word in the actual ZF207 source. The lengths are push19, cons27, each parameter copy7, incT1, and each field read14.

The six logical heads occupy these consecutive source intervals, with the right endpoint excluded:

| Chronological head | Source interval | Macro interval |
|---|---|---|
| head6 |503..786|29..50|
| head5 |786..1085|50..75|
| head4 |1085..1381|75..97|
| head3 |1381..1677|97..119|
| head2 |1677..1908|119..138|
| head1 |1908..2258|138..164|

The operations before503 emit GEN and rho8 and perform both field reads. The final pointed gate begins at2258. These parts remain fixed in the permutation experiment.

An expression evaluator implements the exact AXSymbolic operations using arbitrary expression atoms, implication-code constructors, successor, and addition with zero simplification. It checks all720 permutations of the six head blocks. Every permutation preserves the final pointed-gate expression, parameter expressions, remaining input fields, and the multiset of final stack entries. This is a symbolic equality check over arbitrary inputs, not a finite sample of numeric register values. It supports a paper proof that head reordering preserves the axiom family; the proof-search scheduler's index translation and literal runtime remain separate obligations for any eventual candidate.

Two initial rebuilders added overhead. Reassembling whole head bodies gave a best synthesis count233. Segmenting their exact instruction words into existing closed donor subtrees improved that to221. Neither result is a lower bound. The compiler can lose sharing already present in the baseline.

A separate local compiler addresses the identity problem. It checks that compiling the unchanged source returns the exact207-state table, not merely an equivalent allocation. For a local change it retains unchanged decoder entries and can overwrite pure ancestors only when they have one incoming transition and their old source roles are not reused. It tried2,164 nonidentity assemblies of contiguous two-to-six-head permutations. The smallest altered synthesis table had215 states, from swapping the final two heads. No <=206 candidate was emitted, so no full symbolic primitive or startup check was justified on this family. These compiler outputs have not been accepted as correct new machines.

Other bounded negative experiments in this packet:

*4,128 closed-donor reassemblies of original source subtrees, with no improved state count.
*187,453 coordinated-rotation walk visits, covering182,254 distinct graphs and depths through63, including existing-pair reuse. No reduction was found. This is not an exhaustive search of all transformations.
*107,642 helper-routed merge actions across130 pairs with one common transition row. Every action was screened against the10,864 canonical, startup and symbolic-interior decoder contexts. None passed. This extends the earlier experiment that only chose rows from one of the two merged states, but still is not an impossibility proof.
*A48-input diagnostic of108 closed source roles found no matching output signatures. This finite diagnostic is not a proof of inequivalence.

The most useful next step is a source compiler that preserves the existing shared subexpressions across head boundaries while supporting reordered outputs. The current exact macro intervals and symbolic output checker allow that work without guessing which source leaves implement an axiom. Another possible route is independent parameter renaming inside universally instantiated head schemas, but that would need an explicit coverage argument for the native scheduler before acceptance.

All processes in this packet terminated. No Lean build, remote computation, publication, or author contact occurred. Earlier rejected206 tables remain rejected. The accepted conventional ZF-internal comparison for the207 baseline is unchanged.
