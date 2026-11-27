module
public import Champion.PRA243.Meaning

public section

theorem PRA243.halts_iff_horn_refutable :
    M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] []) ↔
      Nonempty (PRA243.Horn.Derivation (PRA243.Horn.equal PRA243.Horn.zero PRA243.Horn.succ)) := by
  sorry
