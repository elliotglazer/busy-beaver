module
public import Champion.PRA243.Proof.EquationCompiler.PackedTuples

public section

#check PRA243.EquationCompiler.pack
#check PRA243.EquationCompiler.projection
#check PRA243.EquationCompiler.applyCode
#check PRA243.EquationCompiler.eqRefl
#print axioms PRA243.EquationCompiler.eqRefl
#check PRA243.EquationCompiler.pairCongruence
#print axioms PRA243.EquationCompiler.pairCongruence
#check PRA243.EquationCompiler.pairEta
#print axioms PRA243.EquationCompiler.pairEta
#check PRA243.EquationCompiler.pairComposition
#print axioms PRA243.EquationCompiler.pairComposition
#check PRA243.EquationCompiler.leftIdentity
#print axioms PRA243.EquationCompiler.leftIdentity
#check PRA243.EquationCompiler.packCongruence
#print axioms PRA243.EquationCompiler.packCongruence
#check PRA243.EquationCompiler.packComposition
#print axioms PRA243.EquationCompiler.packComposition
#check PRA243.EquationCompiler.projectionEquation
#print axioms PRA243.EquationCompiler.projectionEquation
#check PRA243.EquationCompiler.packEta
#print axioms PRA243.EquationCompiler.packEta
#check PRA243.EquationCompiler.applicationCongruence
#print axioms PRA243.EquationCompiler.applicationCongruence
#check PRA243.EquationCompiler.zeroDefinition
#print axioms PRA243.EquationCompiler.zeroDefinition
#check PRA243.EquationCompiler.compositionDefinition
#print axioms PRA243.EquationCompiler.compositionDefinition

open PRA243.Horn PRA243.EquationCompiler

example (n : Nat) (a : Fin n → Nat) (i : Fin n) :
    Derivation (equal (compose (projection n i) (pack n a)) (a i)) :=
  projectionEquation n a i

example (n : Nat) (a b : Fin n → Nat) (f : Nat)
    (earlier : ∀ i, Derivation (equal (a i) (b i))) :
    Derivation (equal (applyCode n f a) (applyCode n f b)) :=
  applicationCongruence n f a b earlier

example (m : Nat) (g : Nat) (fs : Fin (m + 1) → Nat) (a : Nat) :
    Derivation (equal (compose (compose g (pack (m + 1) fs)) a)
      (compose g (pack (m + 1) (fun i => compose (fs i) a)))) :=
  compositionDefinition m g fs a
