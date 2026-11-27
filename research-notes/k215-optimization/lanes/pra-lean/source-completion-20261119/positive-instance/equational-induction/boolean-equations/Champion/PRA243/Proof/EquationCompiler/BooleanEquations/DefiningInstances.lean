module
public import Champion.PRA243.Proof.EquationCompiler.FiniteEquations

/-! Concrete source-equation instances. All carriers and defining certificates
are the frozen StandardPRA ones. This file depends on the pending, uncompiled
finite-equation compiler. It does not translate StandardPRA.Derivation. -/

@[expose] public section
namespace PRA243.EquationCompiler.BooleanEquations
open PRA243.StandardPRA (Function Term finCase fzero)
set_option autoImplicit false

/-- An empty tail is the unique one-coordinate constant vector. -/
theorem fin_case_empty {n : Nat} (t : Term n) :
    finCase t (fun i : Fin 0 => (Fin.elim0 i : Term n)) = (fun _ : Fin 1 => t) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

/-- The zero defining certificate, actually substituted at every argument. -/
def zero_at {a n : Nat} (args : Fin a → Term n) :
    EquationDerivation (.app (.zero a) args) Term.zero := by
  have p := EquationDerivation.subst
    (EquationDerivation.defining (StandardPRA.DefiningEquation.zero a)) args
  simpa only [termSubstZero] using p

/-- Projection uses the actual finite coordinate, without an evaluation oracle. -/
def projection_at {a n : Nat} (i : Fin a) (args : Fin a → Term n) :
    EquationDerivation (.app (.proj i) args) (args i) :=
  .subst (.defining (.proj i)) args

/-- Composition uses the frozen positive outer arity. -/
def composition_at {a b n : Nat} (g : Function (b + 1))
    (fs : Fin (b + 1) → Function a) (args : Fin a → Term n) :
    EquationDerivation (.app (.comp g fs) args)
      (.app g (fun i => .app (fs i) args)) :=
  .subst (.defining (.comp g fs)) args

/-- REC0 in any source context, including zero parameters and closed terms. -/
def recursion_zero_at {a n : Nat} (g : Function a) (h : Function (a + 2))
    (args : Fin a → Term n) :
    EquationDerivation (.app (.primRec g h) (finCase Term.zero args)) (.app g args) := by
  simpa only [termSubstAppFinCase, termSubstZero] using
    (EquationDerivation.subst (EquationDerivation.defining
      (StandardPRA.DefiningEquation.recZero g h)) args)

/-- RECS retains the exact order index, previous result, then parameters. -/
def recursion_succ_at {a n : Nat} (g : Function a) (h : Function (a + 2))
    (index : Term n) (args : Fin a → Term n) :
    EquationDerivation (.app (.primRec g h) (finCase (Term.succ index) args))
      (.app h (finCase index
        (finCase (.app (.primRec g h) (finCase index args)) args))) := by
  simpa only [termSubstAppFinCase, termSubstFinCase, termSubstSucc] using
    (EquationDerivation.subst (EquationDerivation.defining
      (StandardPRA.DefiningEquation.recSucc g h)) (finCase index args))

/-- A real unary congruence proof, consumed by the concrete arithmetic chains. -/
def unary_congr {n : Nat} (f : Function 1) {s t : Term n}
    (p : EquationDerivation s t) :
    EquationDerivation (.app f (fun _ => s)) (.app f (fun _ => t)) :=
  .congr f (fun _ => s) (fun _ => t) (fun _ => p)

/-- Binary congruence is a finite family of the two supplied source proofs. -/
def binary_congr {n : Nat} (f : Function 2) {s t u v : Term n}
    (p : EquationDerivation s t) (q : EquationDerivation u v) :
    EquationDerivation (.app f (finCase s (fun _ => u)))
      (.app f (finCase t (fun _ => v))) :=
  .congr f _ _ (fun i => Fin.cases p (fun _ => q) i)

end PRA243.EquationCompiler.BooleanEquations
