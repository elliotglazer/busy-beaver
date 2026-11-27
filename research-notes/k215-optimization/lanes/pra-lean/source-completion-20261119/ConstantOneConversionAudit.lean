module
public import Champion.PRA243.Proof.ConstantOneConversion

public section

#check PRA243.Proof.ConstantOneConversion.fromConstantOne
#print axioms PRA243.Proof.ConstantOneConversion.fromConstantOne
#check PRA243.Proof.ConstantOneConversion.toConstantOne
#print axioms PRA243.Proof.ConstantOneConversion.toConstantOne

example (h : PRA243.Horn.Derivation
    (PRA243.Horn.equal PRA243.Horn.zero
      (PRA243.Horn.compose PRA243.Horn.succ PRA243.Horn.zero))) :
    PRA243.Horn.Derivation (PRA243.Horn.equal PRA243.Horn.zero PRA243.Horn.succ) :=
  PRA243.Proof.ConstantOneConversion.fromConstantOne h

example (h : PRA243.Horn.Derivation
    (PRA243.Horn.equal PRA243.Horn.zero PRA243.Horn.succ)) :
    PRA243.Horn.Derivation (PRA243.Horn.equal PRA243.Horn.zero
      (PRA243.Horn.compose PRA243.Horn.succ PRA243.Horn.zero)) :=
  PRA243.Proof.ConstantOneConversion.toConstantOne h
