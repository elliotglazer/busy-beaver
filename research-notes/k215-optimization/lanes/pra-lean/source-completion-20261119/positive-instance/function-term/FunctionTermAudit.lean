module
public import Champion.PRA243.Proof.EquationCompiler.TermCompilation

public section

#check PRA243.EquationCompiler.rawRecCode
#print axioms PRA243.EquationCompiler.rawRecCode
#check PRA243.EquationCompiler.functionCode
#print axioms PRA243.EquationCompiler.functionCode
#check PRA243.EquationCompiler.nullaryConstancy
#print axioms PRA243.EquationCompiler.nullaryConstancy
#check PRA243.EquationCompiler.nullaryComposition
#print axioms PRA243.EquationCompiler.nullaryComposition
#check PRA243.EquationCompiler.termCode
#print axioms PRA243.EquationCompiler.termCode
#check PRA243.EquationCompiler.closedTermCode
#print axioms PRA243.EquationCompiler.closedTermCode
#check PRA243.EquationCompiler.termSubstitution
#print axioms PRA243.EquationCompiler.termSubstitution
#check PRA243.EquationCompiler.termCongruence
#print axioms PRA243.EquationCompiler.termCongruence
#check PRA243.EquationCompiler.substituteEquation
#print axioms PRA243.EquationCompiler.substituteEquation
#check PRA243.EquationCompiler.zeroInstance
#print axioms PRA243.EquationCompiler.zeroInstance
#check PRA243.EquationCompiler.projectionInstance
#print axioms PRA243.EquationCompiler.projectionInstance
#check PRA243.EquationCompiler.compositionInstance
#print axioms PRA243.EquationCompiler.compositionInstance

open PRA243.Horn PRA243.EquationCompiler

example (f : PRA243.StandardPRA.Function 0) (v : Nat) :
    Derivation (equal (compose (functionCode f) v) (functionCode f)) :=
  nullaryConstancy f v

example (k l : Nat) (t : PRA243.StandardPRA.Term (k + 1))
    (sigma : Fin (k + 1) → PRA243.StandardPRA.Term (l + 1)) :
    Derivation (equal (termCode (t.subst sigma))
      (compose (termCode t) (pack (k + 1) (fun i => termCode (sigma i))))) :=
  termSubstitution t sigma

example (k l : Nat) (s t : PRA243.StandardPRA.Term (k + 1))
    (earlier : Derivation (equal (termCode s) (termCode t)))
    (sigma : Fin (k + 1) → PRA243.StandardPRA.Term (l + 1)) :
    Derivation (equal (termCode (s.subst sigma)) (termCode (t.subst sigma))) :=
  substituteEquation s t earlier sigma

example (k m n : Nat) (g : PRA243.StandardPRA.Function (m + 1))
    (fs : Fin (m + 1) → PRA243.StandardPRA.Function n)
    (args : Fin n → PRA243.StandardPRA.Term (k + 1)) :
    Derivation (equal (termCode (.app (.comp g fs) args))
      (termCode (.app g (fun i => .app (fs i) args)))) :=
  compositionInstance n g fs args

example (t : PRA243.StandardPRA.Term 0) :
    closedTermCode t =
      termCode (t.rename (fun i => Fin.elim0 i) : PRA243.StandardPRA.Term 1) := rfl
