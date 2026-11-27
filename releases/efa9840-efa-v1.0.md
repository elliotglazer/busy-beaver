# efa9840-efa-v1.0

The tagged commit freezes the 9,840-state deterministic binary machine and the paper argument
\[
\mathrm{EFA}\vdash
\neg\exists H\,\operatorname{FlatHalt}_{M_{9840}}(H)
\leftrightarrow \operatorname{Con}(\mathrm{EFA1}).
\]

EFA1 is ordinary elementary function arithmetic in the binary-exponentiation presentation: the nine successor, arithmetic and order axioms, with induction for every bounded formula and all parameters. Proofs may contain unrestricted intermediate first-order formulas. Histories are literal rectangular single-step binary tape traces from the blank two-sided tape. State 0 is initial, halt 9840 is separate and excluded from the working-state count.

This is a paper result under [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md), with tracked author verification and independent coordinator-agent review. It is not a Lean certificate or a competitive state record.

## Complete packet and checks

The [machine packet](../machines/efa9840/README.md) includes the complete [TeX](../machines/efa9840/efa9840.tex), [15-page PDF](../machines/efa9840/efa9840.pdf), all 61 clauses, ordinary-theory definition, source generators, literal table, arbitrary-stack invariants, fixed-height elementary bounds, claim inventory and adverse findings. Its original corrected [SHA256SUMS.json](../machines/efa9840/SHA256SUMS.json) binds 70 files.

The literal table SHA256 is 73badcc9e8093869eaa094af2d407bf9d4bc72a5876e8ff3f9f2ba97522d8f47. It contains 19,680 transition rows. Graph reachability of every working state was checked; blank-tape visitation of all states is not asserted.

The coordinator reviewed the ordinary-proof/calculus/ROM/physical-table composition, including capture avoidance, shifted bounded-quantifier bounds, parameters in induction, typing at theorem constructors, fixed elementary search bounds and reverse extraction from full physical histories. A separate literal parser and malformed-table controls were used. The final publication copy was independently regenerated in a fresh directory: all 70 inputs and 9 generated artifacts matched exactly after 6 commands. The checks include 940 stack fixtures, 34,224 binary local windows, the 1,946,757-step startup, semantic examples and 5 compiler mutation controls. See the [reproduction receipt](../evidence/efa9840-release-reproduction.json).

Run the Python script [verify-efa-release.py](../archive-tools/verify-efa-release.py) with --node PATH_TO_NODE and --work-root EXISTING_WRITABLE_DIRECTORY to reproduce these checks. Python 3.12.14 and Node 24.22.3 were used.

## Retained correction and limits

The first freeze mislabeled an LF-normalized specification hash as the physical file hash. The corrected exporter separately records the exact CRLF bytes and their LF normalization. The specification values and transition table did not change. [F17](../machines/efa9840/FINDINGS.md), the [recoverable preimage](../evidence/efa9840-binding-correction/preimage/RECONSTRUCTION.md), and the [final root receipt](../evidence/direct-theory-review-20261127/FINAL-EFA9840-ARTIFACT-REVIEW.json) preserve the finding and its resolution. Root inspected all 15 original PDF pages and the changed final page; the other 14 final rasters are identical.

Finite tests supplement the mathematical arbitrary-input arguments. This release does not promote EFA303 or the experimental smaller backends, does not alter Q's B requirement, and makes no claim of independent human verification. The supplemental [release manifest](../evidence/efa9840-release-manifest.json) binds this release's final files; the earlier direct-release manifest remains historical to its own tag.

Repository visibility remains private.
