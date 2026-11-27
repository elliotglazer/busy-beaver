module
public import Champion.PRA243.Meaning

public section

#check (M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] []) ↔
      Nonempty (PRA243.Horn.Derivation (PRA243.Horn.equal PRA243.Horn.zero PRA243.Horn.succ)) : Prop)

#check (M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] []) ↔
      Nonempty (PRA243.StandardPRA.Derivation (PRA243.StandardPRA.Formula.falsum :
        PRA243.StandardPRA.Formula 0)) : Prop)

#check ((¬ M6.Zip.Halts PRA243.machine (M6.Zip.zc 0 [] [])) ↔ PRA243.StandardPRA.Consistent : Prop)

#print axioms PRA243.StandardPRA.Consistent
#print axioms PRA243.Horn.Derivation
#print axioms PRA243.machine
