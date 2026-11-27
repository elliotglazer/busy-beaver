module
public import Champion.EFA303.Proof.FormulaRenamingFreshness

/-!
Literal inverse of fresh-variable substitution in the frozen named syntax.
Source: review/efa1-alpha-substitution-source.txt, section 1, BACK.
The concluding existence theorem combines the proved FWD, BACK and FRESH facts.
-/

public section
namespace EFA1.Syntax

/-- The literal Boolean membership test agrees with absence from its list. -/
theorem hasNat_false_iff_not_mem (x : Nat) (xs : List Nat) :
    hasNat x xs = false ↔ x ∉ xs := by
  constructor
  · intro h
    induction xs with
    | nil => exact List.not_mem_nil
    | cons y ys ih =>
        have hs : (x == y) = false ∧ hasNat x ys = false :=
          Bool.or_eq_false_iff.mp h
        have hxy : x ≠ y :=
          fun he => Bool.eq_false_iff.mp hs.1 (beq_iff_eq.mpr he)
        exact List.not_mem_cons_of_ne_of_not_mem hxy (ih hs.2)
  · exact hasNat_false_of_not_mem x xs

private theorem names_fresh_left {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ xs :=
  fun hx => h (List.mem_append.mpr (Or.inl hx))

private theorem names_fresh_right {x : Nat} {xs ys : List Nat}
    (h : x ∉ xs ++ ys) : x ∉ ys :=
  fun hx => h (List.mem_append.mpr (Or.inr hx))

/-- Absence from all names implies absence from the actual free-variable list. -/
theorem not_free_of_not_mem_formulaNames (a : Formula) (y : Nat)
    (fresh : y ∉ formulaNames a) : y ∉ freeVars a := by
  induction a with
  | falsum => exact List.not_mem_nil
  | eq t u => exact fresh
  | lt t u => exact fresh
  | imp a b iha ihb =>
      exact List.not_mem_append
        (iha (names_fresh_left fresh)) (ihb (names_fresh_right fresh))
  | all i a ih =>
      exact fun h => ih (List.not_mem_of_not_mem_cons fresh) (List.mem_filter.mp h).1

/-- The result of a fresh variable substitution has the exact reverse substitution. -/
theorem subst_var_inverse_of_fresh (a b : Formula) (x y : Nat)
    (fresh : y ∉ formulaNames a) (success : subst? a x (.var y) = some b) :
    subst? b y (.var x) = some a := by
  induction a generalizing b with
  | falsum =>
      have hb : Formula.falsum = b := Option.some.inj success
      subst b
      rfl
  | eq t u =>
      have hb : Formula.eq (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      simp only [subst?, substTerm_var_inverse t x y (names_fresh_left fresh),
        substTerm_var_inverse u x y (names_fresh_right fresh)]
  | lt t u =>
      have hb : Formula.lt (substTerm t x (.var y)) (substTerm u x (.var y)) = b :=
        Option.some.inj success
      subst b
      simp only [subst?, substTerm_var_inverse t x y (names_fresh_left fresh),
        substTerm_var_inverse u x y (names_fresh_right fresh)]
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
              have ra := iha a' (names_fresh_left fresh) ha
              have rc := ihc c' (names_fresh_right fresh) hc
              simp only [subst?, ra, rc]
              rfl
  | all i a ih =>
      simp only [subst?] at success
      split at success
      next _ =>
        have hb : Formula.all i a = b := Option.some.inj success
        subst b
        exact subst_eq_of_not_free (.all i a) y (.var x)
          (not_free_of_not_mem_formulaNames (.all i a) y fresh)
      next long =>
        have hix : i ≠ x := by
          intro hi
          subst i
          apply long
          simp only [beq_self_eq_true, Bool.true_or]
        have hiy : i ≠ y := Ne.symm (List.ne_of_not_mem_cons fresh)
        have capture : hasNat i (termVars (.var x)) = false :=
          hasNat_false_of_not_mem i [x] (by
            simpa only [List.mem_singleton] using hix)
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
              have reverse := ih a' (List.not_mem_of_not_mem_cons fresh) ha
              by_cases short : (i == y || !(hasNat y (freeVars a'))) = true
              · have no_y : y ∉ freeVars a' := by
                  rcases Bool.or_eq_true_iff.mp short with hi | hn
                  · exact False.elim (hiy (eq_of_beq hi))
                  · apply (hasNat_false_iff_not_mem y (freeVars a')).mp
                    simpa only [Bool.not_eq_true'] using hn
                have unchanged := subst_eq_of_not_free a' y (.var x) no_y
                have same : a' = a := Option.some.inj (unchanged.symm.trans reverse)
                subst a'
                exact subst_eq_of_not_free (.all i a) y (.var x)
                  (not_free_of_not_mem_formulaNames (.all i a) y fresh)
              · simp only [subst?, short, capture, Bool.false_eq_true, ite_false, reverse]
                rfl

/-- The source's fresh renaming supplies both successful substitutions and freshness. -/
theorem exists_subst_var_inverse (a : Formula) (x y : Nat) (hne : x ≠ y)
    (fresh : y ∉ formulaNames a) :
    ∃ b : Formula, subst? a x (.var y) = some b ∧
      subst? b y (.var x) = some a ∧ x ∉ freeVars b ∧ y ∉ freeVars a := by
  obtain ⟨b, success, hx⟩ := exists_subst_var_fresh a x y hne fresh
  exact ⟨b, success, subst_var_inverse_of_fresh a b x y fresh success, hx,
    not_free_of_not_mem_formulaNames a y fresh⟩

end EFA1.Syntax
