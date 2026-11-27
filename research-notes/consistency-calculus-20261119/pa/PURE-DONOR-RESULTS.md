# PA pure-donor reconstruction experiments

The NF+AxCount200 reconstruction suggests a physical allocator distinct from the previous constraint-based allocator. Its recipe reuses old decoder subtrees whose full entrance path preserves each symbol and moves right, and builds other branch states by hash-consing their exact two transition rows. These experiments apply that method to the pinned PA196 source and table. The best retained PA machine remains196 states.

The implementation keeps every old row except the two rows of the decoder root84. It rebuilds that root from reused donors and newly hash-consed branch states, then counts states graph-reachable from literal start74. This is a physical table count, not a count of source nodes. The original identity source reconstructs exactly the original transition map. An altered candidate would still need every symbolic primitive check, its interior decoder returns, and exact blank startup.

PA196 offers177 distinct source subtrees reached by pure entrance paths. These donors do not form a complete instruction basis. In particular, no pure donor directly implements the control leaf CC3. Some old decoder entries modify and restore the address prefix before executing that instruction. Relocating their source subtree without preserving its physical context cannot be justified by equal source syntax.

Three bounded searches completed:

| Transformation | Candidates attempted | Physically constructible | Best state count |
|---|---:|---:|---:|
| Independent three-parameter permutations in six heads |46,656|1, the identity|196|
| Six-head order, all42 outer binary shapes, three fixed internal forest shapes |90,720|0|No table|
| Closed exact-word subtree rotations through three search levels |10,590|18|196|

The first two searches fail donor closure at CC3 for every changed candidate. The rotation search constructs tables with196 through201 states. None improves196, so no new candidate was submitted to the full runtime acceptance checks. The search is not a lower bound and does not show that a better source layout or physical allocator is impossible.

The next concrete requirement for this allocator is a relocatable control macro which includes CC3 with its correct address-frame behavior, or a donor cover that preserves that behavior while changing useful larger blocks. Adding an ordinary source-DAG node does not automatically supply such a physical macro.

Scripts and receipts are pure_donor_heads.py, pure_donor_order.py, pure_donor_rotations.py, and their corresponding pure-donor-*-receipt.json files. Source inputs and the public verification archive were read-only. No Lean build or unbounded machine run occurred.
