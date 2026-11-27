module
public import Champion.PRA243.Proof.EquationCompiler.FiniteEquations

/-! A closed, assumption-free use of the actual finite equation compiler.
The recursively defined counter starts at zero and increments its previous
value. Its equation with the input variable is proved by the no-parameter
Goodstein rule, not evaluated or supplied as a compiler hypothesis. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
open PRA243.StandardPRA (finCase fzero)
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- The real two-input update description selects the previous value. -/
def counterStep : StandardPRA.Function 2 :=
  .comp .succ (fun _ => .proj (fzero : Fin 1).succ)

/-- The exact frozen parameter-free recursion constructor. -/
def counterFunction : StandardPRA.Function 1 :=
  .primRec (.zero 0) counterStep

/-- Apply that actual function to the one-variable source context. -/
def counterTerm : StandardPRA.Term 1 := .app counterFunction StandardPRA.Term.var

/-- The same update as source term, with the order (index, previous value). -/
def counterUpdate : StandardPRA.Term 2 := StandardPRA.Term.succ (.var (fzero : Fin 1).succ)

/-- REC0 followed by the nullary zero defining equation supplies the real base. -/
def counterBaseProof : EquationDerivation
    (counterTerm.subst goodsteinBase)
    ((StandardPRA.Term.var (fzero : Fin 1)).subst goodsteinBase) :=
  .trans (.defining (.recZero (.zero 0) counterStep)) (.defining (.zero 0))

/-- RECS, composition and projection definitions supply the real counter step. -/
def counterStepProof : EquationDerivation
    (counterTerm.subst goodsteinStep) (counterUpdate.subst (goodsteinUpdate counterTerm)) := by
  let args : Fin 2 → StandardPRA.Term 1 := goodsteinUpdate counterTerm
  have recursion : EquationDerivation (counterTerm.subst goodsteinStep)
      (.app counterStep args) := .defining (.recSucc (.zero 0) counterStep)
  have composition : EquationDerivation (.app counterStep args)
      (.app .succ (fun _ => .app (.proj (fzero : Fin 1).succ) args)) :=
    .subst (.defining (.comp .succ (fun _ => .proj (fzero : Fin 1).succ))) args
  have projection : EquationDerivation
      (.app (.proj (fzero : Fin 1).succ) args) counterTerm :=
    .subst (.defining (.proj (fzero : Fin 1).succ)) args
  exact .trans recursion (.trans composition
    (.congr .succ (fun _ => .app (.proj (fzero : Fin 1).succ) args)
      (fun _ => counterTerm) (fun _ => projection)))

/-- The comparator's update is its literal successor substitution. -/
def counterComparisonStep : EquationDerivation
    (counterUpdate.subst (goodsteinUpdate (.var (fzero : Fin 1))))
    ((StandardPRA.Term.var (fzero : Fin 1)).subst goodsteinStep) :=
  .refl (StandardPRA.Term.succ (.var (fzero : Fin 1)))

/-- Actual finite source proof of counter(n)=n, using all three preceding proofs. -/
def counterEquation : EquationDerivation counterTerm (.var (fzero : Fin 1)) :=
  .goodstein counterTerm (.var fzero) counterUpdate
    counterBaseProof counterStepProof counterComparisonStep

/-- The full finite interpreter consumes that real parameter-free induction tree. -/
theorem counterCompiled :
    Nonempty (Derivation (equal (termCode counterTerm) identity)) :=
  equationInContext counterEquation

/-- Actual source substitution supplies every finite context, including context zero. -/
def counterInstance {n : Nat} (t : StandardPRA.Term n) :
    EquationDerivation (counterTerm.subst (finCase t (fun i => Fin.elim0 i))) t :=
  .subst counterEquation (finCase t (fun i => Fin.elim0 i))

/-- A genuine closed consumer uses the exact existing dummy-code convention. -/
theorem counterClosedCompiled (t : StandardPRA.Term 0) :
    Nonempty (Derivation (equal
      (closedTermCode (counterTerm.subst (finCase t (fun i => Fin.elim0 i))))
      (closedTermCode t))) :=
  closedEquation (counterInstance t)

end PRA243.EquationCompiler
