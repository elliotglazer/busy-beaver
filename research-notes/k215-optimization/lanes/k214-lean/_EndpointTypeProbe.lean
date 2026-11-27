module
public import _DenseMeaningProbe
public import _ZFCMeaningProbe

-- Type elaboration only. No endpoint proof is asserted by this file.
#check (M6.Zip.Halts K214.Literal.machine K214.Literal.blank ↔
  SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot : Prop)
#check ((¬ M6.Zip.Halts K214.Literal.machine K214.Literal.blank) ↔
  ¬ SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot : Prop)
