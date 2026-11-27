module
public import Champion.PRA243.Proof.EquationCompiler.BooleanEquations.Functions

/-! Actual finite Goodstein proofs and Horn consumers for the zero-test bit.
All three induction premises are produced below. They are never caller inputs.
The imported induction compiler is source-prepared, pending review/elaboration. -/

@[expose] public section
namespace PRA243.EquationCompiler.BooleanEquations
open PRA243.StandardPRA (Function Term finCase fzero)
open PRA243.Horn
set_option autoImplicit false
attribute [local irreducible] compose pairing iterate equal imp

/-- The exact one-variable term N(x). -/
def zeroTestTerm : Term 1 := zeroTest (.var fzero)

/-- Boolean double negation is N(N(N(x)))=N(x), not N(N(x))=x. -/
def tripleZeroTestTerm : Term 1 := zeroTest (zeroTest zeroTestTerm)

/-- The displayed implication has two occurrences of the actual zero-test bit. -/
def selfImplicationTerm : Term 1 := implication zeroTestTerm zeroTestTerm

/-- N(N(N(0))) becomes N(N(1)) and then N(0). -/
def triple_base : EquationDerivation
    (tripleZeroTestTerm.subst goodsteinBase) (zeroTestTerm.subst goodsteinBase) := by
  have p : EquationDerivation
      (zeroTest (zeroTest (zeroTest (Term.zero : Term 0)))) (zeroTest Term.zero) :=
    .trans (unary_congr zeroTestFunction (unary_congr zeroTestFunction zero_test_zero))
      (unary_congr zeroTestFunction zero_test_one)
  simpa only [tripleZeroTestTerm, zeroTestTerm, zero_test_subst] using p

/-- At a successor, the nested zero tests reduce as 0, 1, 0. -/
def triple_step : EquationDerivation (tripleZeroTestTerm.subst goodsteinStep)
    ((Term.zero : Term 2).subst (goodsteinUpdate tripleZeroTestTerm)) := by
  let x : Term 1 := .var fzero
  have p : EquationDerivation (zeroTest (zeroTest (zeroTest (Term.succ x)))) Term.zero :=
    .trans (unary_congr zeroTestFunction (unary_congr zeroTestFunction (zero_test_succ x)))
      (.trans (unary_congr zeroTestFunction zero_test_zero) zero_test_one)
  simpa only [tripleZeroTestTerm, zeroTestTerm, zero_test_subst, termSubstZero] using p

/-- The common update is literal zero; the comparator's step reverses N(Sx)=0. -/
def triple_comparator_step : EquationDerivation
    ((Term.zero : Term 2).subst (goodsteinUpdate zeroTestTerm))
    (zeroTestTerm.subst goodsteinStep) := by
  simpa only [termSubstZero, zeroTestTerm, zero_test_subst] using
    (EquationDerivation.symm (zero_test_succ (Term.var (fzero : Fin 1))))

/-- Actual parameter-free Goodstein tree, with the three displayed proof children. -/
def zero_test_triple : EquationDerivation tripleZeroTestTerm zeroTestTerm :=
  .goodstein tripleZeroTestTerm zeroTestTerm Term.zero
    triple_base triple_step triple_comparator_step

/-- Imp(N(0),N(0)) becomes Imp(1,1), which selects 1. -/
def self_implication_base : EquationDerivation
    (selfImplicationTerm.subst goodsteinBase) ((one : Term 1).subst goodsteinBase) := by
  have p : EquationDerivation
      (implication (zeroTest (Term.zero : Term 0)) (zeroTest Term.zero)) one :=
    .trans (binary_congr implicationFunction zero_test_zero zero_test_zero)
      (implication_succ Term.zero one)
  simpa only [selfImplicationTerm, zeroTestTerm, implication_subst, zero_test_subst,
    one_subst] using p

/-- Imp(N(Sx),N(Sx)) becomes Imp(0,0), whose false antecedent selects 1. -/
def self_implication_step : EquationDerivation (selfImplicationTerm.subst goodsteinStep)
    ((one : Term 2).subst (goodsteinUpdate selfImplicationTerm)) := by
  let x : Term 1 := .var fzero
  have p : EquationDerivation (implication (zeroTest (Term.succ x)) (zeroTest (Term.succ x))) one :=
    .trans (binary_congr implicationFunction (zero_test_succ x) (zero_test_succ x))
      (implication_zero Term.zero)
  simpa only [selfImplicationTerm, zeroTestTerm, implication_subst, zero_test_subst,
    one_subst] using p

/-- The comparator and the common update are both the actual constant one. -/
def self_implication_comparator_step : EquationDerivation
    ((one : Term 2).subst (goodsteinUpdate (one : Term 1)))
    ((one : Term 1).subst goodsteinStep) := by
  simpa only [one_subst] using (EquationDerivation.refl (one : Term 1))

/-- The actual finite induction producer has no Booleanity or correctness input. -/
def zero_test_self_implication : EquationDerivation selfImplicationTerm (one : Term 1) :=
  .goodstein selfImplicationTerm one one
    self_implication_base self_implication_step self_implication_comparator_step

/-- Simultaneous substitution transports the proved bit identity to any frozen term. -/
def zero_test_triple_at {n : Nat} (t : Term n) :
    EquationDerivation (zeroTest (zeroTest (zeroTest t))) (zeroTest t) := by
  simpa only [tripleZeroTestTerm, zeroTestTerm, zero_test_subst] using
    (EquationDerivation.subst zero_test_triple (fun _ : Fin 1 => t))

/-- This transport also covers the empty source context; no dummy assumption is added. -/
def zero_test_self_implication_at {n : Nat} (t : Term n) :
    EquationDerivation (implication (zeroTest t) (zeroTest t)) one := by
  simpa only [selfImplicationTerm, zeroTestTerm, implication_subst, zero_test_subst,
    one_subst] using
    (EquationDerivation.subst zero_test_self_implication (fun _ : Fin 1 => t))

/-- Actual Horn proof existence in every nonempty source context. -/
theorem zero_test_triple_compiled {k : Nat} (t : Term (k + 1)) :
    Nonempty (Derivation (equal (termCode (zeroTest (zeroTest (zeroTest t))))
      (termCode (zeroTest t)))) :=
  equationInContext (zero_test_triple_at t)

theorem zero_test_self_implication_compiled {k : Nat} (t : Term (k + 1)) :
    Nonempty (Derivation (equal (termCode (implication (zeroTest t) (zeroTest t)))
      (termCode (one : Term (k + 1))))) :=
  equationInContext (zero_test_self_implication_at t)

/-- Closed consumers use the compiler's exact existing closed-term embedding. -/
theorem zero_test_triple_closed (t : Term 0) :
    Nonempty (Derivation (equal (closedTermCode (zeroTest (zeroTest (zeroTest t))))
      (closedTermCode (zeroTest t)))) :=
  closedEquation (zero_test_triple_at t)

theorem zero_test_self_implication_closed (t : Term 0) :
    Nonempty (Derivation (equal (closedTermCode (implication (zeroTest t) (zeroTest t)))
      (closedTermCode (one : Term 0)))) :=
  closedEquation (zero_test_self_implication_at t)

end PRA243.EquationCompiler.BooleanEquations
