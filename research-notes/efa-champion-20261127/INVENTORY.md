# Claim and artifact inventory

This is the EFA lane's frozen review bundle, 27 November 2026. Per-file SHA256 values are in `SHA256SUMS.json`. The parent performs the final Protocol A archive/tagging step.

| ID | Claim or evidence | Source and method | Status |
|---|---|---|---|
| EFA-C01 | Exact 61-clause grammar for ordinary binary-power EFA1 | `rules.py`, `clauses.tex`, `rom/spec.json`; manuscript §§2–3 and Appendix A | Author paper argument; root mathematical review reported no issue |
| EFA-C02 | Ordinary named proofs ↔ de Bruijn clause certificates, internally in EFA | Manuscript §3: explicit environments for MP/GEN, action identities, alpha conversion, fixed arithmetic instance derivations and bounded induction | Paper proof; full executable Hilbert proof-printer not implemented |
| EFA-C03 | Clause certificates ↔ successful ROM trials | `rom/stored.mjs`, manuscript §4; independent record decoder plus semantic fixtures | Structural paper proof with executable finite checks |
| EFA-C04 | Every malformed trial terminates; shortlex reaches every certificate script | Manuscript §§4,7; explicit polynomial M(L),T(L),U(L) and shortlex rank | Paper bound using only syntactic bounded invariants |
| EFA-C05 | VM bit stacks ↔ arbitrary framed four-symbol tapes | `rom/table.mjs`, manuscript §5; carry/shift/return induction | Paper proof; 940 finite regressions are supplementary |
| EFA-C06 | Four-symbol steps ↔ binary local macros on all tapes | `rom/check-core.mjs`, manuscript §5; explicit read bound and exhaustive 34,224 neighborhoods | Passed finite exhaustive check |
| EFA-C07 | Binary state quotient preserves every step | Every retained quotient row compared in `checkQuotient` | Passed, 8,016 body states |
| EFA-C08 | Exact blank startup loads the ROM and guard | Full replay by `checkLoader`, manuscript §6 | Passed, 1,946,757 steps; head −21,903; left exterior allowed explicitly |
| EFA-C09 | Exact table has 9,840 states and 19,680 total rows | `rom/ordinary-rom.tm`, `rom/receipt.json`, root independent parser/reproduction | Passed; all states graph reachable |
| EFA-C10 | Ordinary refutations ↔ ordinary flat literal halting histories provably in EFA | Manuscript §§7–8; fixed-height elementary witness printers and bounded invariants | Author paper composition; root mathematical review reported no issue; no Lean claim |
| EFA-T01 | Ten grammar/VM fixtures | `fixtures.py`, `rom/fixtures.json`, `rom/semantic-checks.json` | Passed, including power, nested substitution, parameterized bounded induction, order, MP, GEN and UI |
| EFA-T02 | Malformed/corrupted inputs rejected | `rom/grammar-checks.json`, `rom/semantic-checks.json`, `rom/mutations.json` | Wrong goal/truncation for each fixture, invalid bounded formulas, changed ROM, five compiler corruptions |
| EFA-H01 | EFA303's exact physical machine and startup | `verify_baseline.py`, `baseline-reproduction.json`, `baseline/` | Independently reproduced; 303 working states |
| EFA-H02 | EFA303 external equivalence with ordinary EFA1 | Archived source/model proofs and independent conventional-chain acceptance in `evidence/` | Inherited accepted external result; not an EFA-internal theorem |
| EFA-O01 | Elementary raw-calculus→ordinary EFA transport for EFA303 | `INTERNAL_TRANSPORT.md`; bounded graph and SUM source proofs in `evidence/` | Proposal; ordinary fixed template library not supplied |
| EFA-O02 | Elementary ordinary EFA→raw-calculus transport and complete literal-run bound for EFA303 | `FINDINGS.md` F08–F09 | Open; no claim from generic cut elimination or candidate-index bound |
| EFA-X01 | Smaller historical direct7 source synthesis/transplant | `transplant.py`, `repair_entries.py`, `experiments/` | Rejected/incomplete; all counterexamples retained |

The bundle includes all lane research notes. The direct 9,840-state table was generated from the ordinary grammar, not from PA184 or from EFA303. The donor ROM implementation was copied privately from the PRA lane and the generic checker was updated to its 413c5829 revision. The adapted mutation checker uses EFA's actual width16 loader.

The theorem uses the binary-power EFA1 presentation explicitly. A separate unary-exponentiation presentation comparison is not silently asserted. It does not assert EFA's own consistency or nonhalting individually. No simulation prefix is evidence that a consistency machine never halts.