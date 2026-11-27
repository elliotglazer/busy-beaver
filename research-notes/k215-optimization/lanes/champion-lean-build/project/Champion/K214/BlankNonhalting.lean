module
public import Champion.K214.Meaning
public section

theorem K214.blankNonhalting_iff_zfc_consistent :
    (¬ M6.Zip.Halts K214.Literal.machine K214.Literal.blank) ↔
      ¬ SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot := by
  sorry
