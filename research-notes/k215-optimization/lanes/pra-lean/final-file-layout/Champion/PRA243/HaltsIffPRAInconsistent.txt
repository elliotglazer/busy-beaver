module
public import Champion.PRA243.Meaning

public section

theorem PRA243.halts_iff_pra_inconsistent :
    M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] []) ↔
      Nonempty (PRA243.StandardPRA.Derivation (PRA243.StandardPRA.Formula.falsum :
        PRA243.StandardPRA.Formula 0)) := by
  sorry
