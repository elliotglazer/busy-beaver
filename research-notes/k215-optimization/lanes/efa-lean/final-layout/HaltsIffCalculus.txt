module
public import Champion.EFA303.Meaning

public section

namespace EFA303

theorem halts_iff_calculus :
    M6.Zip.Halts machine blank ↔ Nonempty (Calculus.Derivation 1) := by
  sorry

end EFA303
