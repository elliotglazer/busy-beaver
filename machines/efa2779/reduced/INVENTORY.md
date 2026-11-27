# EFA2779 claim inventory

| Claim | Evidence | Boundary |
|---|---|---|
| Ordinary EFA1 proof/certificate equivalence | Frozen `../efa9840.tex`, especially §3; corrected input hash in the reduced paper | Paper proof, unrestricted first-order formulas, binary-power presentation |
| Actual reduced machine | `efa2779.tm`, SHA256 5a847cdc3a36117855fbcdc6a4c0ae6aa8c88b387cc230d8b52438b1bfdfe0a1 | 2779 working states; total 5558 rows; all graph reachable |
| Shared header compiler | `header.mjs`, `check-glue.mjs`, `decoded-header-receipt.json`, paper §§2–4 | All-size framed-store argument, exhaustive finite glue and core checks |
| Blank start | Full width 16 loader replay in receipt | 1946757 steps, exact tape and guard, arbitrary far-left exterior permitted |
| Valid read-row coverage | `partial.mjs`, paper §5 | Complete invariant families; not a sample of successful proof scripts |
| Literal projection | `partial-certificate.json`, `check-partial.mjs` | All 5565 equations, 2779 classes, one covered halt; corruption rejected |
| No further full-state quotient | `check-final-quotient.mjs` | 2779 graph-reachable states and 2779 maximal exact full-table classes |
| EFA internal flat-history equivalence | `efa2779.tex`, §6 with baseline syntax maps | Explicit elementary forward/reverse bounds; no generic primitive-recursive-totality assumption |
| Synthetic accepting blank run | Both reduced builder receipts | 29545 literal transitions, including initialization and final halt |
| Independent reconstruction | Z agent's independently written bounded-window simulator and review ledger | No call to cover/foldPartial; same 5565 rows and complete masks, no fault found |
| PDF layout | `pdf-check-2779/QA.md` | All five pages visually inspected; no clipping or overflow |

The two donor Markdown files are labeled references, retaining their original Z-specific examples only as provenance. Their example numbers are not EFA claims. The reduced EFA paper is the applicable statement. The baseline EFA9840 manifest explicitly excludes this experimental directory so its immutable preimage remains identifiable.

Historical intermediates `efa3546.tm` and `efa3179.tm` plus their receipts and the initial header paper are retained. They do not replace the best checked 2779-state output. Publication, final release status and repository tagging belong to root.