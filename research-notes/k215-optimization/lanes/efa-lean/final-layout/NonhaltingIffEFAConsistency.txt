module
public import Champion.EFA303.Meaning

public section

namespace EFA303

theorem nonhalting_iff_efa_consistency :
    (¬ M6.Zip.Halts machine blank) ↔ ¬ Nonempty (EFA1.Derivation EFA1.Formula.falsum) := by
  sorry

end EFA303
