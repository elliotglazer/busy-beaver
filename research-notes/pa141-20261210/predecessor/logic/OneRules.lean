module

public import TwoND

/-! Derived rules of the two-sort proof system for the singleton interpretation. -/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Two

open FOFormula

variable {Γ : List FOFormula} {A B C : FOFormula} {x y : Nat}

def FreshCtx (x : Nat) (Γ : List FOFormula) := ∀ θ ∈ Γ, θ.hasFree x = false

theorem freshNil (x : Nat) : FreshCtx x [] := by intro _ h; cases h

theorem FreshCtx.cons (h : FreshCtx x Γ) (hc : C.hasFree x = false) : FreshCtx x (C :: Γ) := by
  intro θ hθ
  cases hθ with
  | head => exact hc
  | tail _ ht => exact h _ ht

namespace Deriv

theorem head (h : Form A) : Deriv (A :: Γ) A := .hyp h (List.Mem.head _)

theorem tail (d : Deriv Γ A) : Deriv (B :: Γ) A := .weaken (fun _ h => List.Mem.tail _ h) d

theorem closed (d : Deriv [] A) : Deriv Γ A := .weaken (by intro _ h; cases h) d

theorem cut (d : Deriv Γ A) (e : Deriv (A :: Γ) B) : Deriv Γ B := .impE (.impI d.form e) d

theorem reductio (h : Form A) (d : Deriv (.not A :: Γ) .bot) : Deriv Γ A :=
  .impE (.dne h) (.impI h.not d)

theorem pair (d : Deriv Γ A) (e : Deriv Γ B) : Deriv Γ (.and A B) :=
  .impI ⟨d.form,e.form.not⟩ (.impE (.impE (head ⟨d.form,e.form.not⟩) d.tail) e.tail)

theorem left (d : Deriv Γ (.and A B)) : Deriv Γ A := by
  have ha : Form A := d.form.1.1
  have hb : Form B := d.form.1.2.1
  exact reductio ha (.impE d.tail (.impI ha (.impE (.efq hb.not)
    (.impE (head ha.not).tail (head ha)))))

theorem right (d : Deriv Γ (.and A B)) : Deriv Γ B := by
  have ha : Form A := d.form.1.1
  have hb : Form B := d.form.1.2.1
  exact reductio hb (.impE d.tail (.impI ha (head hb.not).tail))

theorem fwd (d : Deriv Γ (.iff A B)) (e : Deriv Γ A) : Deriv Γ B := .impE d.left e

theorem rev (d : Deriv Γ (.iff A B)) (e : Deriv Γ B) : Deriv Γ A := .impE d.right e

theorem inl (d : Deriv Γ A) (h : Form B) : Deriv Γ (.or A B) :=
  .impI d.form.not (.impE (.efq h) (.impE (head d.form.not) d.tail))

theorem inr (h : Form A) (d : Deriv Γ B) : Deriv Γ (.or A B) := .impI h.not d.tail

theorem casesOr (d : Deriv Γ (.or A B)) (e : Deriv (A :: Γ) C) (f : Deriv (B :: Γ) C) :
    Deriv Γ C := by
  have ha : Form A := d.form.1.1
  have hb : Form B := d.form.2
  have hna : Deriv (.not C :: Γ) (.not A) :=
    .impI ha (.impE (head e.form.not).tail (.impE (tail (tail (.impI ha e))) (head ha)))
  exact reductio e.form (.impE (head e.form.not)
    (.impE (tail (.impI hb f)) (.impE d.tail hna)))

theorem exSame (x : Nat) (d : Deriv Γ A) : Deriv Γ (.ex x A) :=
  .impI (φ := .all x (.not A)) d.form.not
    (.impE (.allSelf (head (A := .all x (.not A)) d.form.not)) d.tail)

theorem exAt (h : Form A) (hxy : tag x = tag y) (hb : A.hasBound y = false)
    (d : Deriv Γ (A.subst x y)) : Deriv Γ (.ex x A) := by
  have hv : (FOFormula.not A).hasBound y = false := by rw [FOFormula.not, hasBound, hb]; rfl
  exact .impI (φ := .all x (.not A)) h.not
    (.impE (.allE hxy hv (head (A := .all x (.not A)) h.not)) d.tail)

/-- Same-slot existential discharge needs only free-variable checks. -/
theorem casesEx (d : Deriv Γ (.ex x A)) (hΓ : FreshCtx x Γ) (hf : B.hasFree x = false)
    (e : Deriv (A :: Γ) B) : Deriv Γ B := by
  have ha : Form A := d.form.1.1
  have hnb : (FOFormula.not B).hasFree x = false := by rw [FOFormula.not, hasFree, hf]; rfl
  refine reductio e.form (.impE d.tail (.allI (hΓ.cons hnb) (.impI ha ?_)))
  exact .impE (head e.form.not).tail (.impE (tail (tail (.impI ha e))) (head ha))

theorem symmEq (d : Deriv Γ (.eq x y)) : Deriv Γ (.eq y x) :=
  .impE (.impE (.eqTrans d.form rfl) d) (.eqRefl _)

end Deriv

theorem free_imp {i : Nat} (ha : A.hasFree i = false) (hb : B.hasFree i = false) :
    (FOFormula.imp A B).hasFree i = false := by rw [hasFree, ha, hb]; rfl
theorem free_neg {i : Nat} (ha : A.hasFree i = false) : (FOFormula.not A).hasFree i = false :=
  free_imp ha rfl
theorem free_and {i : Nat} (ha : A.hasFree i = false) (hb : B.hasFree i = false) :
    (FOFormula.and A B).hasFree i = false := free_neg (free_imp ha (free_neg hb))
theorem free_or {i : Nat} (ha : A.hasFree i = false) (hb : B.hasFree i = false) :
    (FOFormula.or A B).hasFree i = false := free_imp (free_neg ha) hb
theorem free_iff {i : Nat} (ha : A.hasFree i = false) (hb : B.hasFree i = false) :
    (FOFormula.iff A B).hasFree i = false := free_and (free_imp ha hb) (free_imp hb ha)
theorem free_all {i : Nat} (x : Nat) (ha : A.hasFree i = false) :
    (FOFormula.all x A).hasFree i = false := by rw [hasFree, ha, Bool.and_false]
theorem free_ex {i : Nat} (x : Nat) (ha : A.hasFree i = false) :
    (FOFormula.ex x A).hasFree i = false := free_neg (free_all _ (free_neg ha))
theorem free_all_self (x : Nat) (A : FOFormula) : (FOFormula.all x A).hasFree x = false := by
  rw [hasFree, natEq_self]; rfl
theorem free_ex_self (x : Nat) (A : FOFormula) : (FOFormula.ex x A).hasFree x = false :=
  free_neg (free_all_self _ _)
theorem free_mem {i : Nat} (hx : i ≠ x) (hy : i ≠ y) : (FOFormula.mem x y).hasFree i = false := by
  rw [hasFree, natEq_false_of_ne hx, natEq_false_of_ne hy]; rfl
theorem free_eq {i : Nat} (hx : i ≠ x) (hy : i ≠ y) : (FOFormula.eq x y).hasFree i = false := by
  rw [hasFree, natEq_false_of_ne hx, natEq_false_of_ne hy]; rfl

#print axioms Deriv.casesEx
#print axioms Deriv.casesOr
end ConjectureMachines.Zf173.Logic.Two
