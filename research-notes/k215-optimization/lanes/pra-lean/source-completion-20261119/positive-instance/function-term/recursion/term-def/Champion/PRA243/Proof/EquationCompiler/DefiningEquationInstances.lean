module
public import Champion.PRA243.Proof.EquationCompiler.TermRecursionInstances

/-! All five literal DefiningEquation cases under actual simultaneous substitution.
The source certificate is in Prop, so the aggregate result remains in Prop as
Nonempty of an actual Horn derivation. Individual instances remain data-driven
Type-valued constructors; no choice or changed source carrier is introduced. -/

@[expose] public section
namespace PRA243.EquationCompiler
open PRA243.Horn
open PRA243.StandardPRA (finCase fzero)
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- The frozen nullary zero term is unchanged by every simultaneous substitution. -/
theorem termSubstZero {n m : Nat} (sigma : Fin n → StandardPRA.Term m) :
    (StandardPRA.Term.zero : StandardPRA.Term n).subst sigma = StandardPRA.Term.zero := by
  apply congrArg (StandardPRA.Term.app (StandardPRA.Function.zero 0))
  funext i
  exact Fin.elim0 i

/-- The actual unary successor constructor commutes with simultaneous substitution. -/
theorem termSubstSucc {n m : Nat} (t : StandardPRA.Term n)
    (sigma : Fin n → StandardPRA.Term m) :
    (StandardPRA.Term.succ t).subst sigma = StandardPRA.Term.succ (t.subst sigma) := rfl

/-- Substitution preserves the source's exact finite head/tail vector. -/
theorem termSubstFinCase {n m a : Nat} (head : StandardPRA.Term n)
    (tail : Fin a → StandardPRA.Term n) (sigma : Fin n → StandardPRA.Term m) :
    (fun i => (finCase head tail i).subst sigma) =
      finCase (head.subst sigma) (fun i => (tail i).subst sigma) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- Consume the vector equation inside an actual Function application. -/
theorem termSubstAppFinCase {n m a : Nat} (f : StandardPRA.Function (a + 1))
    (head : StandardPRA.Term n) (tail : Fin a → StandardPRA.Term n)
    (sigma : Fin n → StandardPRA.Term m) :
    (StandardPRA.Term.app f (finCase head tail)).subst sigma =
      .app f (finCase (head.subst sigma) (fun i => (tail i).subst sigma)) :=
  congrArg (StandardPRA.Term.app f) (termSubstFinCase head tail sigma)

/-- Reassemble every coordinate of an actual substitution vector. -/
theorem termFinCaseEta {n m : Nat} (sigma : Fin (n + 1) → StandardPRA.Term m) :
    finCase (sigma fzero) (fun i => sigma i.succ) = sigma := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- An identity substitution leaves every frozen term unchanged. -/
theorem termSubstIdentity {n : Nat} (t : StandardPRA.Term n) :
    t.subst StandardPRA.Term.var = t := by
  induction t with
  | var i => rfl
  | app f args ih =>
      apply congrArg (StandardPRA.Term.app f)
      funext i
      exact ih i

/-- Substitution by variable terms is exactly the existing frozen rename operation. -/
theorem termSubstVariables {n m : Nat} (t : StandardPRA.Term n) (rho : Fin n → Fin m) :
    t.subst (fun i => .var (rho i)) = t.rename rho := by
  induction t with
  | var i => rfl
  | app f args ih =>
      apply congrArg (StandardPRA.Term.app f)
      funext i
      exact ih i

/-- All five source DEF cases yield actual Horn proofs after arbitrary substitution.
The Nonempty conclusion respects the exact frozen Prop-to-Type boundary. -/
theorem definingEquationInstance {n k : Nat} {s t : StandardPRA.Term n}
    (d : StandardPRA.DefiningEquation s t)
    (sigma : Fin n → StandardPRA.Term (k + 1)) :
    Nonempty (Derivation (equal (termCode (s.subst sigma)) (termCode (t.subst sigma)))) := by
  cases d with
  | zero n =>
      rw [termSubstZero]
      exact ⟨zeroInstance n sigma⟩
  | proj i => exact ⟨projectionInstance _ i sigma⟩
  | comp g fs => exact ⟨compositionInstance _ g fs sigma⟩
  | recZero g h =>
      simpa only [termSubstAppFinCase, termSubstZero] using
        (Nonempty.intro (recursionZeroInstance g h sigma))
  | recSucc g h =>
      have proof := recursionSuccInstance g h (sigma fzero) (fun i => sigma i.succ)
      rw [termFinCaseEta sigma] at proof
      simpa only [termSubstAppFinCase, termSubstFinCase, termSubstSucc] using
        (Nonempty.intro proof)

/-- Actual source equations in a nonempty context consume the aggregate at identity. -/
theorem definingEquationInContext {k : Nat} {s t : StandardPRA.Term (k + 1)}
    (d : StandardPRA.DefiningEquation s t) :
    Nonempty (Derivation (equal (termCode s) (termCode t))) := by
  simpa only [termSubstIdentity] using definingEquationInstance d StandardPRA.Term.var

/-- Actual closed equations use the unchanged explicit one-variable dummy embedding. -/
theorem closedDefiningEquation {s t : StandardPRA.Term 0}
    (d : StandardPRA.DefiningEquation s t) :
    Nonempty (Derivation (equal (closedTermCode s) (closedTermCode t))) := by
  have proof := definingEquationInstance (k := 0) d
    (fun i => StandardPRA.Term.var (Fin.elim0 i : Fin 1))
  simpa only [termSubstVariables, closedTermCode] using proof

end PRA243.EquationCompiler
