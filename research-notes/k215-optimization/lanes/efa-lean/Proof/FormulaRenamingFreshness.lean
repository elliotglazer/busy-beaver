module
public import Champion.EFA303.Proof.FreshFormulaSubstitution
public import Champion.EFA303.Proof.FreshTermRenaming

/-!
The formula FRESH property from the exact source's successful substitution.
Source: review/efa1-alpha-substitution-source.txt, section 1.
The final existence theorem consumes the already proved fresh-success result.
-/

public section
namespace EFA1.Syntax

private theorem not_mem_of_hasNat_false (x : Nat) (xs : List Nat)
    (h : hasNat x xs = false) : x ∉ xs := by
  induction xs with
  | nil => exact List.not_mem_nil
  | cons y ys ih =>
      have hs : (x == y) = false ∧ hasNat x ys = false :=
        Bool.or_eq_false_iff.mp h
      have hxy : x ≠ y :=
        fun he => Bool.eq_false_iff.mp hs.1 (beq_iff_eq.mpr he)
      exact List.not_mem_cons_of_ne_of_not_mem hxy (ih hs.2)

/-- A variable bound by the outer quantifier is not free in that formula. -/
theorem not_free_all_self (x : Nat) (a : Formula) :
    x ∉ freeVars (.all x a) := by
  intro h
  have hn : x ≠ x := bne_iff_ne.mp (List.mem_filter.mp h).2
  exact hn rfl

private theorem not_free_all_of_not_free (i x : Nat) (a : Formula)
    (h : x ∉ freeVars a) : x ∉ freeVars (.all i a) :=
  fun hx => h (List.mem_filter.mp hx).1

/-- Every successful renaming to a distinct name removes the old free name. -/
theorem not_free_of_subst_var (a b : Formula) (x y : Nat) (hne : x ≠ y)
    (success : subst? a x (.var y) = some b) : x ∉ freeVars b := by
  induction a generalizing b with
  | falsum =>
      have hb : Formula.falsum = b := Option.some.inj success
      subst b
      exact List.not_mem_nil
  | eq t u =>
      have hb : Formula.eq (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      exact List.not_mem_append
        (not_mem_substTerm_var t x y hne) (not_mem_substTerm_var u x y hne)
  | lt t u =>
      have hb : Formula.lt (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      exact List.not_mem_append
        (not_mem_substTerm_var t x y hne) (not_mem_substTerm_var u x y hne)
  | imp a c iha ihc =>
      cases ha : subst? a x (.var y) with
      | none =>
          simp only [subst?, ha] at success
          cases success
      | some a' =>
          cases hc : subst? c x (.var y) with
          | none =>
              simp only [subst?, ha, hc] at success
              cases success
          | some c' =>
              simp only [subst?, ha, hc] at success
              have hb : Formula.imp a' c' = b := Option.some.inj success
              subst b
              exact List.not_mem_append (iha a' ha) (ihc c' hc)
  | all i a ih =>
      simp only [subst?] at success
      split at success
      next hs =>
        have hb : Formula.all i a = b := Option.some.inj success
        subst b
        rcases Bool.or_eq_true_iff.mp hs with hix | hno
        · have hi : i = x := eq_of_beq hix
          subst i
          exact not_free_all_self x a
        · have hn : hasNat x (freeVars a) = false := by
            simpa only [Bool.not_eq_true'] using hno
          exact not_free_all_of_not_free i x a
            (not_mem_of_hasNat_false x (freeVars a) hn)
      next _ =>
        split at success
        next _ => cases success
        next _ =>
          cases ha : subst? a x (.var y) with
          | none =>
              simp only [ha] at success
              cases success
          | some a' =>
              simp only [ha] at success
              have hb : Formula.all i a' = b := Option.some.inj success
              subst b
              exact not_free_all_of_not_free i x a' (ih a' ha)

/-- Fresh variable substitution supplies both its result and the FRESH property. -/
theorem exists_subst_var_fresh (a : Formula) (x y : Nat) (hne : x ≠ y)
    (fresh : y ∉ formulaNames a) :
    ∃ b : Formula, subst? a x (.var y) = some b ∧ x ∉ freeVars b := by
  obtain ⟨b, success⟩ := exists_subst_var_of_fresh a x y fresh
  exact ⟨b, success, not_free_of_subst_var a b x y hne success⟩

end EFA1.Syntax
