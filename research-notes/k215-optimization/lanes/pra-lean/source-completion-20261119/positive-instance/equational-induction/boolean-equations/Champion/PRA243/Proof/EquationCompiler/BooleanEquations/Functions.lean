module
public import Champion.PRA243.Proof.EquationCompiler.BooleanEquations.DefiningInstances

/-! Frozen-language arithmetic descriptions and literal finite proofs.
Truth is successor zero. zeroTest is one at zero and zero at a successor.
No semantic interpretation or assumed truth/comparison theorem is used. -/

@[expose] public section
namespace PRA243.EquationCompiler.BooleanEquations
open PRA243.StandardPRA (Function Term finCase fzero)
set_option autoImplicit false

/-- A term for the true bit, in every finite source context. -/
def one {n : Nat} : Term n := Term.succ Term.zero

/-- The constant-one description at its actual arity. -/
def oneFunction (a : Nat) : Function a := .comp .succ (fun _ => .zero a)

/-- N(0)=1 and N(Sx)=0, with the frozen parameter-free recursion. -/
def zeroTestFunction : Function 1 := .primRec (oneFunction 0) (.zero 2)

/-- Pred(0)=0 and Pred(Sx)=x. Update coordinate zero is the old index. -/
def predecessorFunction : Function 1 := .primRec (.zero 0) (.proj (0 : Fin 2))

/-- C(0,a,b)=a and C(Sx,a,b)=b. Update coordinate three is parameter b. -/
def conditionalFunction : Function 3 :=
  .primRec (.proj (0 : Fin 2)) (.proj (3 : Fin 4))

/-- Imp(x,y)=C(x,1,y), with all three actual component descriptions. -/
def implicationFunction : Function 2 :=
  .comp conditionalFunction
    (finCase (.proj (0 : Fin 2)) (finCase (oneFunction 2) (fun _ => .proj (1 : Fin 2))))

def zeroTest {n : Nat} (t : Term n) : Term n := .app zeroTestFunction (fun _ => t)
def predecessor {n : Nat} (t : Term n) : Term n := .app predecessorFunction (fun _ => t)
def conditional {n : Nat} (t a b : Term n) : Term n :=
  .app conditionalFunction (finCase t (finCase a (fun _ => b)))
def implication {n : Nat} (s t : Term n) : Term n :=
  .app implicationFunction (finCase s (fun _ => t))

/-- COMP then ZERO, lifted through successor, produces the true constant. -/
def one_at {a n : Nat} (args : Fin a → Term n) :
    EquationDerivation (.app (oneFunction a) args) one :=
  .trans (composition_at .succ (fun _ => .zero a) args)
    (unary_congr .succ (zero_at args))

/-- REC0 and the preceding actual constant-one proof. -/
def zero_test_zero {n : Nat} : EquationDerivation (zeroTest (Term.zero : Term n)) one := by
  have p := EquationDerivation.trans
    (recursion_zero_at (oneFunction 0) (.zero 2) (fun i : Fin 0 => (Fin.elim0 i : Term n)))
    (one_at (fun i : Fin 0 => (Fin.elim0 i : Term n)))
  simpa only [fin_case_empty, zeroTest, zeroTestFunction] using p

/-- RECS followed by the two-input zero equation. -/
def zero_test_succ {n : Nat} (t : Term n) :
    EquationDerivation (zeroTest (Term.succ t)) Term.zero := by
  let args : Fin 0 → Term n := Fin.elim0
  have p := EquationDerivation.trans (recursion_succ_at (oneFunction 0) (.zero 2) t args)
    (zero_at (finCase t
      (finCase (.app zeroTestFunction (finCase t args)) args)))
  simpa only [args, fin_case_empty, zeroTest, zeroTestFunction] using p

/-- The one-input equation is an instance of the successor equation. -/
def zero_test_one {n : Nat} : EquationDerivation (zeroTest (one : Term n)) Term.zero :=
  zero_test_succ Term.zero

/-- REC0 followed by the nullary zero equation. -/
def predecessor_zero {n : Nat} :
    EquationDerivation (predecessor (Term.zero : Term n)) Term.zero := by
  have p := EquationDerivation.trans
    (recursion_zero_at (.zero 0) (.proj (0 : Fin 2)) (fun i : Fin 0 => (Fin.elim0 i : Term n)))
    (zero_at (fun i : Fin 0 => (Fin.elim0 i : Term n)))
  simpa only [fin_case_empty, predecessor, predecessorFunction] using p

/-- RECS followed by projection of the index, not the previous result. -/
def predecessor_succ {n : Nat} (t : Term n) :
    EquationDerivation (predecessor (Term.succ t)) t := by
  let args : Fin 0 → Term n := Fin.elim0
  have p := EquationDerivation.trans
    (recursion_succ_at (.zero 0) (.proj (0 : Fin 2)) t args)
    (projection_at (0 : Fin 2) (finCase t
      (finCase (.app predecessorFunction (finCase t args)) args)))
  simpa only [args, fin_case_empty, predecessor, predecessorFunction] using p

/-- The first parameter is the actual REC0 result. -/
def conditional_zero {n : Nat} (a b : Term n) :
    EquationDerivation (conditional Term.zero a b) a :=
  .trans (recursion_zero_at (.proj (0 : Fin 2)) (.proj (3 : Fin 4)) (finCase a (fun _ => b)))
    (projection_at (0 : Fin 2) (finCase a (fun _ => b)))

/-- The second parameter is the actual RECS result. -/
def conditional_succ {n : Nat} (t a b : Term n) :
    EquationDerivation (conditional (Term.succ t) a b) b :=
  .trans (recursion_succ_at (.proj (0 : Fin 2)) (.proj (3 : Fin 4)) t (finCase a (fun _ => b)))
    (projection_at (3 : Fin 4)
      (finCase t (finCase (conditional t a b) (finCase a (fun _ => b)))))

/-- COMP and all three component equations produce the exact conditional term. -/
def implication_def {n : Nat} (s t : Term n) :
    EquationDerivation (implication s t) (conditional s one t) := by
  let args : Fin 2 → Term n := finCase s (fun _ => t)
  let fs : Fin 3 → Function 2 :=
    finCase (.proj (0 : Fin 2)) (finCase (oneFunction 2) (fun _ => .proj (1 : Fin 2)))
  refine EquationDerivation.trans (composition_at conditionalFunction fs args) ?_
  refine EquationDerivation.congr conditionalFunction
    (fun i => .app (fs i) args) (finCase s (finCase one (fun _ => t))) ?_
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
  · exact projection_at (0 : Fin 2) args
  · exact one_at args
  · exact projection_at (1 : Fin 2) args

/-- The false antecedent case is a derived equation for arbitrary consequent. -/
def implication_zero {n : Nat} (t : Term n) :
    EquationDerivation (implication Term.zero t) one :=
  .trans (implication_def Term.zero t) (conditional_zero one t)

/-- Every successor antecedent selects the consequent. -/
def implication_succ {n : Nat} (s t : Term n) :
    EquationDerivation (implication (Term.succ s) t) t :=
  .trans (implication_def (Term.succ s) t) (conditional_succ s one t)

/-- Syntactic substitution laws use the frozen substitution, in all arities. -/
theorem one_subst {n m : Nat} (sigma : Fin n → Term m) :
    (one : Term n).subst sigma = one := by
  simp only [one, termSubstSucc, termSubstZero]

theorem zero_test_subst {n m : Nat} (t : Term n) (sigma : Fin n → Term m) :
    (zeroTest t).subst sigma = zeroTest (t.subst sigma) := rfl

theorem predecessor_subst {n m : Nat} (t : Term n) (sigma : Fin n → Term m) :
    (predecessor t).subst sigma = predecessor (t.subst sigma) := rfl

theorem conditional_subst {n m : Nat} (t a b : Term n) (sigma : Fin n → Term m) :
    (conditional t a b).subst sigma =
      conditional (t.subst sigma) (a.subst sigma) (b.subst sigma) := by
  simp only [conditional, termSubstAppFinCase, termSubstFinCase]

theorem implication_subst {n m : Nat} (s t : Term n) (sigma : Fin n → Term m) :
    (implication s t).subst sigma = implication (s.subst sigma) (t.subst sigma) := by
  simp only [implication, termSubstAppFinCase]

end PRA243.EquationCompiler.BooleanEquations
