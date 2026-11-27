# Coordinator review of PRA241

27 November 2026. Independent review of the six decoder edits and the 243-to-241 quotient, building on the accepted ordinary-PRA proof of PRA243 at tag pra243-pra-v2.0.

## Mathematical scope

The full ordinary first-order PRA proof predicate, primitive-recursive function-description syntax, parameterized quantifier-free induction, H11 source calculus, and register program are unchanged. The new manuscript is assembled from the exact accepted PRA243 TeX by explicit title/table/runtime replacements and two new final sections. I read the complete assembly script, the new sections, and the changed symbolic checker. The old mathematical proof is not replaced by a finite test.

The six altered sparse rows are (519,0), (1307,0), (577,0), (577,1), (578,0), (578,1). The altered native table still has 243 working controls. Its pairs {519,1307} and {577,578} have equal actions on both read bits. I independently reconstructed the map from native start 74 to dense start 0 and native halt 254 to dense halt 241, and checked every reachable row. These are the only nonsingleton classes. Only native halt maps to dense halt.

The quotient therefore preserves every step on a common tape. Conversely, the native start and successive read bits uniquely lift a dense computation; selecting a general inverse to the quotient is unnecessary. This is a bounded induction on a supplied history and is available in PRA.

The edits themselves are justified by whole-operation replay, not by a purported stepwise equivalence to the old table. Source endpoints continue to be calculated from the original source.sites.json, before executing the changed decoder. The symbolic normalizer, affine runs, arbitrary finite file interface, all 45 protected rows, and complete frame comparison are unchanged. All 5,117 cases succeed, with maximum 542 symbolic steps and outside-span constant 86. The original factor 600 continues to bound the new operations. The full 128,704-step initializer also succeeds for both sparse and dense tables.

## Exact reproduction

The supplied zip has SHA256 1cd53ad6e728b6f9e3504f62f66f716dc348bd7fde8f245b50632d7b42edfe6c. In a fresh extraction I verified all 22 manifest-listed files, ran the four portable commands, reproduced their exact receipts, and checked that none of the manifest-listed files changed. A separate traversal reproduced the quotient classes. The candidate table has 482 working rows and SHA256 7da395ee134e50b7c323fdb335e220ffbd5193a61f1469546e95094b849eaf33.

The semantic negative changes both corresponding halt edges while retaining their quotient match. The symbolic execution then rejects the altered command. The initial coordinator replay script had a newline-normalization error in receipt comparison; correcting that script required no change to the candidate, and the fresh replay passed.

All 24 final PDF pages were rendered and visually inspected. The PDF hash is 9981b74c96bcbef85c8c9fe594ed7768ffa81e773358e41ac77a2b1cd1e2f6a5.

## Conclusion

I accept the transfer of the previously reviewed ordinary-PRA equivalence to the pinned 241-state table as a conventional paper argument supported by exact finite certificates. This is not a Lean proof or an independent human review. The original packet's pending-review label is preserved as provenance; release records must record subsequent reviews separately. No B-level result for Q follows from this PRA theorem.
