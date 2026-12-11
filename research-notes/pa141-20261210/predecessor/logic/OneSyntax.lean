module

public import OneRules

/-! One-sorted formulas interpreted using odd singleton witnesses.
    Slots 0 and 1 are local binders. Original variable x maps to 2*x+2. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.One
open FOFormula Two Two.Deriv

def o (x : Nat) := 2*x + 2
def Obj (x : Nat) := tag x = tag 0 ∧ x ≠ 0
def Odd (a : Nat) := tag a = tag 1

theorem obj (x : Nat) : Obj (o x) := by unfold Obj o tag; constructor <;> omega
theorem o_ne {x y : Nat} (h : x ≠ y) : o x ≠ o y := by unfold o; omega
theorem same (x y : Nat) : tag (o x) = tag (o y) := (obj x).1.trans (obj y).1.symm

theorem Obj.diff {x a : Nat} (h : Obj x) (k : Odd a) : tag x ≠ tag a := by
  rw [h.1, show tag a = tag 1 from k]; decide

theorem Obj.ne {x a : Nat} (h : Obj x) (k : Odd a) : x ≠ a := tag_diff (h.diff k)
theorem Obj.ne1 {x : Nat} (h : Obj x) : x ≠ 1 := h.ne rfl
theorem Odd.ne0 {a : Nat} (k : Odd a) : a ≠ 0 := tag_diff (by rw [show tag a = tag 1 from k]; decide)

def sing (x a : Nat) : FOFormula := .all 0 (.iff (.mem 0 a) (.eq 0 x))
def witness (x y a : Nat) : FOFormula := .and (sing x a) (.mem a y)
def belongs (x y : Nat) : FOFormula := .ex 1 (witness x y 1)

def liftFO : FOFormula → FOFormula
  | .bot => .bot
  | .eq x y => .eq (o x) (o y)
  | .mem x y => belongs (o x) (o y)
  | .imp φ ψ => .imp (liftFO φ) (liftFO ψ)
  | .all x φ => .all (o x) (liftFO φ)

variable {x y z a b : Nat}

theorem sing_form (hx : Obj x) (ha : Odd a) : Form (sing x a) :=
  Form.iff (φ := .mem 0 a) (ψ := .eq 0 x)
    (show tag 0 ≠ tag a from by rw [show tag a = tag 1 from ha]; decide) hx.1.symm

theorem witness_form (hx : Obj x) (hy : Obj y) (ha : Odd a) : Form (witness x y a) :=
  Form.and (sing_form hx ha) (ψ := .mem a y) (hy.diff ha).symm

theorem belongs_form (hx : Obj x) (hy : Obj y) : Form (belongs x y) :=
  Form.ex 1 (witness_form hx hy rfl)

theorem lift_form (φ : FOFormula) : Form (liftFO φ) := by
  induction φ with
  | bot => trivial
  | eq => exact same _ _
  | mem => exact belongs_form (obj _) (obj _)
  | imp φ ψ ih ik => exact ⟨ih,ik⟩
  | all _ _ ih => exact ih

theorem sing_free (hzx : z ≠ x) (hza : z ≠ a) : (sing x a).hasFree z = false := by
  by_cases h : z = 0
  · subst z; exact free_all_self _ _
  exact free_all _ (free_iff (free_mem h hza) (free_eq h hzx))

theorem belongs_free (hzx : z ≠ x) (hzy : z ≠ y) : (belongs x y).hasFree z = false := by
  by_cases h : z = 1
  · subst z; exact free_ex_self _ _
  exact free_ex _ (free_and (sing_free hzx h) (free_mem h hzy))

theorem lift_free {φ : FOFormula} (h : φ.hasFree x = false) :
    (liftFO φ).hasFree (o x) = false := by
  induction φ with
  | bot => rfl
  | eq a b =>
    rw [hasFree, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    exact free_eq (o_ne h.1) (o_ne h.2)
  | mem a b =>
    rw [hasFree, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at h
    exact belongs_free (o_ne h.1) (o_ne h.2)
  | imp _ _ ih ik =>
    rw [hasFree, Bool.or_eq_false_iff] at h; exact free_imp (ih h.1) (ik h.2)
  | all a φ ih =>
    by_cases e : x = a
    · subst a; exact free_all_self _ _
    rw [hasFree, natEq_false_of_ne e, Bool.not_false, Bool.true_and] at h
    exact free_all _ (ih h)

theorem lift_bound {φ : FOFormula} (h : φ.hasBound x = false) :
    (liftFO φ).hasBound (o x) = false := by
  induction φ with
  | bot | eq => rfl
  | mem a b =>
    simp only [liftFO, belongs, witness, sing, FOFormula.ex, FOFormula.iff, FOFormula.and,
      FOFormula.not, hasBound, natEq_false_of_ne (obj x).2, natEq_false_of_ne (obj x).ne1, Bool.or_self]
  | imp _ _ ih ik =>
    rw [hasBound, Bool.or_eq_false_iff] at h; rw [liftFO, hasBound, ih h.1, ik h.2]; rfl
  | all a φ ih =>
    rw [hasBound, Bool.or_eq_false_iff, natEq_eq_false] at h
    rw [liftFO, hasBound, natEq_false_of_ne (o_ne h.1), ih h.2]; rfl

theorem replace_name (a x y : Nat) :
    (if o a = o x then o y else o a) = o (if a = x then y else a) := by
  by_cases h : a = x
  · rw [ite_eq_left (congrArg o h), ite_eq_left h]
  rw [ite_eq_right (o_ne h), ite_eq_right h]

theorem lift_subst (x y : Nat) (φ : FOFormula) :
    (liftFO φ).subst (o x) (o y) = liftFO (φ.subst x y) := by
  induction φ with
  | bot => rfl
  | eq a b => simp only [liftFO, FOFormula.subst, replace_name]
  | mem a b =>
    simp only [liftFO, belongs, witness, sing, FOFormula.ex, FOFormula.iff, FOFormula.and,
      FOFormula.not, FOFormula.subst, ite_eq_right (obj x).2.symm, ite_eq_right (obj x).ne1.symm,
      replace_name]
  | imp _ _ ih ik => simp only [liftFO, FOFormula.subst, ih, ik]
  | all a φ ih =>
    by_cases h : a = x
    · simp only [liftFO, FOFormula.subst, ite_eq_left h, ite_eq_left (congrArg o h)]
    simp only [liftFO, FOFormula.subst, ite_eq_right h, ite_eq_right (o_ne h), ih]

/-- The one-sorted schemes have only the hygiene restrictions needed by their binders. -/
inductive SetAx : FOFormula → Prop where
  | empty {w z : Nat} (hwz : w ≠ z) : SetAx (emptyCol w z)
  | adj {w t y z : Nat} (hwt : w ≠ t) (hwy : w ≠ y) (hwz : w ≠ z)
      (hzt : z ≠ t) (hzy : z ≠ y) : SetAx (adjCol w t y z)
  | sep {w y z : Nat} {φ : FOFormula} (hwy : w ≠ y) (hwz : w ≠ z)
      (hzy : z ≠ y) (hf : φ.hasFree z = false) : SetAx (sepCol w y z φ)

#print axioms lift_form
#print axioms lift_bound
#print axioms lift_subst
end ConjectureMachines.Zf173.Logic.One
