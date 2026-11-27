module
public import Champion.EFA303.Proof.NamedSubstitution

/-!
Success of the frozen partial substitution under complete name freshness.
Source: review/efa1-alpha-substitution-source.txt, section 1, FWD.
The auxiliary support records bound labels as well as term-variable labels.
-/

public section
namespace EFA1.Syntax

/-- All variable labels in a formula, including every binding label. -/
@[expose] def formulaNames : Formula → List Nat
  | .falsum => []
  | .eq a b | .lt a b => termVars a ++ termVars b
  | .imp a b => formulaNames a ++ formulaNames b
  | .all i a => i :: formulaNames a

/-- A replacement variable absent from all names passes every capture check. -/
theorem exists_subst_var_of_fresh (a : Formula) (x y : Nat)
    (fresh : y ∉ formulaNames a) :
    ∃ b : Formula, subst? a x (.var y) = some b := by
  induction a with
  | falsum => exact ⟨.falsum, rfl⟩
  | eq t u =>
      exact ⟨.eq (substTerm t x (.var y)) (substTerm u x (.var y)), rfl⟩
  | lt t u =>
      exact ⟨.lt (substTerm t x (.var y)) (substTerm u x (.var y)), rfl⟩
  | imp a b iha ihb =>
      have fa : y ∉ formulaNames a :=
        fun h => fresh (List.mem_append.mpr (Or.inl h))
      have fb : y ∉ formulaNames b :=
        fun h => fresh (List.mem_append.mpr (Or.inr h))
      obtain ⟨a', ha⟩ := iha fa
      obtain ⟨b', hb⟩ := ihb fb
      refine ⟨.imp a' b', ?_⟩
      simp only [subst?, ha, hb]
      rfl
  | all i a ih =>
      have hyi : y ≠ i := List.ne_of_not_mem_cons fresh
      have hb : hasNat i (termVars (.var y)) = false :=
        hasNat_false_of_not_mem i [y] (by
          simpa only [List.mem_singleton] using Ne.symm hyi)
      by_cases guard : (i == x || !(hasNat x (freeVars a))) = true
      · refine ⟨.all i a, ?_⟩
        simp only [subst?, guard, ite_true]
      · obtain ⟨a', ha⟩ := ih (List.not_mem_of_not_mem_cons fresh)
        refine ⟨.all i a', ?_⟩
        simp only [subst?, guard, hb, Bool.false_eq_true, ite_false, ha]
        rfl

end EFA1.Syntax
