module
public import Champion.PRA243.Meaning

public section

theorem PRA243.nonhalting_iff_pra_consistent :
    (¬ M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] [])) ↔ PRA243.StandardPRA.Consistent := by
  sorry
