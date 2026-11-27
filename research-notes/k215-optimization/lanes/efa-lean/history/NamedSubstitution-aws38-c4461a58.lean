module
public import Champion.EFA303.Meaning

/-!
Structural substitution identities for the exact frozen named EFA1 syntax.
Source: review/efa1-alpha-substitution-source.txt, section 1.
The partial substitution function and all source-facing definitions remain unchanged.
-/

public section
namespace EFA1.Syntax

/-- A name absent from the literal support list fails its Boolean membership test. -/
theorem hasNat_false_of_not_mem (x : Nat) (xs : List Nat) (h : x ∉ xs) :
    hasNat x xs = false := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      have hne : x ≠ y := List.ne_of_not_mem_cons h
      have hb : (x == y) = false :=
        Bool.eq_false_iff.mpr (fun ht => hne (eq_of_beq ht))
      rw [hasNat, hb, ih (List.not_mem_of_not_mem_cons h)]
      rfl

/-- Replacing a variable by itself leaves every term unchanged. -/
theorem substTerm_self (t : Term) (x : Nat) :
    substTerm t x (.var x) = t := by
  induction t with
  | zero => rfl
  | var i =>
      by_cases h : i = x
      · subst i
        simp only [substTerm, ite_true, ite_self]
      · simp only [substTerm, if_neg h]
  | succ a ih => simp only [substTerm, ih]
  | add a b iha ihb => simp only [substTerm, iha, ihb]
  | mul a b iha ihb => simp only [substTerm, iha, ihb]
  | pow a b iha ihb => simp only [substTerm, iha, ihb]

private theorem not_mem_left {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ xs :=
  fun hx => h (List.mem_append.mpr (Or.inl hx))

private theorem not_mem_right {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ ys :=
  fun hx => h (List.mem_append.mpr (Or.inr hx))

/-- Substitution cannot change a term in which its replaced name is absent. -/
theorem substTerm_eq_of_not_mem (t : Term) (x : Nat) (u : Term)
    (h : x ∉ termVars t) : substTerm t x u = t := by
  induction t with
  | zero => rfl
  | var i =>
      have hne : i ≠ x := by
        intro hi
        subst i
        exact h (List.mem_singleton_self x)
      simp only [substTerm, if_neg hne]
  | succ a ih => exact congrArg Term.succ (ih h)
  | add a b iha ihb =>
      simp only [substTerm, iha (not_mem_left h), ihb (not_mem_right h)]
  | mul a b iha ihb =>
      simp only [substTerm, iha (not_mem_left h), ihb (not_mem_right h)]
  | pow a b iha ihb =>
      simp only [substTerm, iha (not_mem_left h), ihb (not_mem_right h)]

/-- Replacing a variable by itself always succeeds, including under shadowing. -/
theorem subst_self (a : Formula) (x : Nat) :
    subst? a x (.var x) = some a := by
  induction a with
  | falsum => rfl
  | eq t u => simp only [subst?, substTerm_self]
  | lt t u => simp only [subst?, substTerm_self]
  | imp a b iha ihb => simp only [subst?, iha, ihb, Option.bind_some]
  | all i a ih =>
      by_cases h : i = x
      · subst i
        simp only [subst?, beq_self_eq_true, Bool.true_or, if_true]
      · have hb : hasNat i (termVars (.var x)) = false :=
          hasNat_false_of_not_mem i [x] (by
            simpa only [List.mem_singleton] using h)
        simp only [subst?, hb, Bool.false_eq_true, ite_false, ih, Option.bind_some, ite_self]

/-- A substitution for a non-free name succeeds with the exact original formula. -/
theorem subst_eq_of_not_free (a : Formula) (x : Nat) (u : Term)
    (h : x ∉ freeVars a) : subst? a x u = some a := by
  induction a with
  | falsum => rfl
  | eq t v =>
      simp only [subst?, substTerm_eq_of_not_mem t x u (not_mem_left h),
        substTerm_eq_of_not_mem v x u (not_mem_right h)]
  | lt t v =>
      simp only [subst?, substTerm_eq_of_not_mem t x u (not_mem_left h),
        substTerm_eq_of_not_mem v x u (not_mem_right h)]
  | imp a b iha ihb =>
      simp only [subst?, iha (not_mem_left h), ihb (not_mem_right h), Option.bind_some]
  | all i a _ =>
      by_cases hi : i = x
      · subst i
        simp only [subst?, beq_self_eq_true, Bool.true_or, if_true]
      · have hx : x ∉ freeVars a := by
          intro hx
          apply h
          exact List.mem_filter.mpr ⟨hx, by
            simpa only [bne_iff_ne] using Ne.symm hi⟩
        have hb := hasNat_false_of_not_mem x (freeVars a) hx
        simp only [subst?, hb, Bool.not_false, Bool.or_true, if_true]

end EFA1.Syntax
