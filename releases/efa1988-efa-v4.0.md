# efa1988-efa-v4.0

This release gives a 1,988-state binary blank-tape machine M and a paper proof that EFA1 proves ordinary Con(EFA1) if and only if M does not halt. EFA1 is the explicit binary-power presentation of elementary arithmetic with full parameterized bounded induction and unrestricted ordinary first-order proofs. The history predicate stores every literal tape row.

The [complete 25-page volume](../machines/efa1988/efa1988-complete.pdf) includes the entire earlier ordinary proof and the new physical argument. See the [literal table](../machines/efa1988/efa1988.tm), [target](../machines/efa1988/PROJECT.md), [inventory](../machines/efa1988/INVENTORY.md), and [findings](../machines/efa1988/FINDINGS.md).

Shared unary-distance splicing, retained parameter fields, deferred cursor clearing and eight fixed literal phrases first reduce EFA2120 to EFA2049. A dense fixed initializer then yields EFA1988. These changes preserve all 61 source clauses and both elementary proof maps. Status is Protocol_A tracked author verification under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with independent [semantic](../machines/efa1988/independent-review/EFA2049-REVIEW.md), [fixed-prefix](../machines/efa1988/independent-review/EFA1988-REVIEW.md), and [coordinator](../evidence/direct-theory-review-20261127/ROOT-EFA1988-REVIEW.md) review. No Lean or independent human verification is claimed.

The [fresh replay](../evidence/efa1988-release-reproduction.json) passed all four documented commands and preserved all 56 pinned input files. It reproduces the exact table and map, 94,303,117 startup transitions, 36,864 entry windows, 260 feasible returns, 816 core cases and 4,054 covered row equations. All 25 PDF pages were rendered and visually checked. The source ordinary-proof translators remain paper algorithms.

Use Node 24 and the four commands in the packet README, or run archive-tools/verify-efa1988-release.py with --source machines/efa1988 --node PATH_TO_NODE --work-root EXISTING_WRITABLE_DIRECTORY --out OUTPUT_JSON. The portable runner makes an isolated copy and verifies the frozen hashes after reproduction.

The table SHA256 is 8f899eca81c37f4aa19b1ce0005173cc4b54f8686ed4bb47ce747c204d2526df. It has 3,976 rows, start 0 and separate halt 1988. The [release manifest](../evidence/efa1988-release-manifest.json) binds the evidence. Earlier tags and findings remain intact. No minimality or global-record claim is made; repository visibility remains private.
