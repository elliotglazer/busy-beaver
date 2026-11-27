module
public import Champion.K214.Meaning
public section

theorem K214.blankHalts_iff_zfc_refutation :
    M6.Zip.Halts K214.Literal.machine K214.Literal.blank ↔
      SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot := by
  sorry
