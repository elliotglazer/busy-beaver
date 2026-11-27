# efa2120-efa-v3.0

This release gives a 2,120-state binary blank-tape machine M and a paper proof that EFA1 proves ordinary Con(EFA1) if and only if M does not halt. EFA1 is the explicit binary-power presentation of elementary arithmetic, with full parameterized bounded induction and unrestricted ordinary first-order proofs. The witness uses every literal tape row.

The [complete 24-page volume](../machines/efa2120/efa2120-complete.pdf) includes the entire earlier ordinary proof and the new physical argument. Both component manuscripts and TeX sources are included. See the [literal table](../machines/efa2120/efa2120.tm), [target](../machines/efa2120/PROJECT.md), [inventory](../machines/efa2120/INVENTORY.md), and [findings](../machines/efa2120/FINDINGS.md).

The unchanged 61 clauses are executed with one shared parameter pool and four fixed literal-push phrases. This saves 659 states from EFA2779. Both arbitrary-field restoration and fixed-height elementary history bounds were reviewed. Status is Protocol_A tracked author verification under [edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with [independent agent review](../evidence/direct-theory-review-20261127/EFA2120-REVIEW.md) and [coordinator review](../evidence/direct-theory-review-20261127/ROOT-EFA2120-REVIEW.md). No Lean or independent human verification is claimed.

The [fresh replay](../evidence/efa2120-release-reproduction.json) passed all three documented commands and preserved every one of the 50 manifest-listed input files. It reproduces the exact table, map, semantic and physical receipts, including all ten ordinary EFA fixtures, whole-pool tests, 34,816 entry windows, 252 feasible returns, 816 core cases and 4,308 projected actions. All 24 PDF pages were rendered and visually checked.

Use Node 24 and the three commands in the packet README. Alternatively run archive-tools/verify-efa-z-release.py with --kind efa2120 --source machines/efa2120 --node PATH_TO_NODE --work-root EXISTING_WRITABLE_DIRECTORY --out OUTPUT_JSON. This makes a fresh isolated copy and verifies the frozen hashes after reproduction.

The table SHA256 is 40411067e94a80ab8884fb3d3ea31005d4af41bfa2fc4820d422beeb651547ab. It has 4,240 rows, start 0 and separate halt 2120. The [release manifest](../evidence/efa2120-release-manifest.json) binds all current evidence. Earlier tags remain unchanged. The old EFA303 internal-calibration gap is outside this result. No minimality or global-record claim is made. Repository visibility remains private.
