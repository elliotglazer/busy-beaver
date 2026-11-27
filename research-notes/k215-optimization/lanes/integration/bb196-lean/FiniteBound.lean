module
public import Mathlib.Data.Nat.Find
@[expose] public section

/-! A finite family of halting-time relations has a least numerical bound.
This generic helper does not assume any bound for the machine family. -/
namespace BusyBeaver196.Finite

/-- Each member that has any witness has a witness below one common bound. -/
theorem exists_bound {α : Type*} (xs : List α) (R : α → Nat → Prop) :
    ∃ k : Nat, ∀ x ∈ xs, (∃ n, R x n) → ∃ n ≤ k, R x n := by
  classical
  induction xs with
  | nil =>
    refine ⟨0, ?_⟩
    intro x hx
    simp only [List.not_mem_nil] at hx
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hx : ∃ n, R x n
    · obtain ⟨j, hj⟩ := hx
      refine ⟨k + j, ?_⟩
      intro y hy hR
      rcases List.mem_cons.mp hy with hxy | hys
      · subst y
        exact ⟨j, Nat.le_add_left j k, hj⟩
      · obtain ⟨n, hn, hnR⟩ := hk y hys hR
        exact ⟨n, Nat.le_trans hn (Nat.le_add_right k j), hnR⟩
    · refine ⟨k, ?_⟩
      intro y hy hR
      rcases List.mem_cons.mp hy with hxy | hys
      · subst y
        exact False.elim (hx hR)
      · exact hk y hys hR

/-- The least bound exists without evaluating any member's halting behavior. -/
theorem exists_least_bound {α : Type*} (xs : List α) (R : α → Nat → Prop) :
    ∃ k : Nat,
      (∀ x ∈ xs, (∃ n, R x n) → ∃ n ≤ k, R x n) ∧
      ∀ j < k, ¬ (∀ x ∈ xs, (∃ n, R x n) → ∃ n ≤ j, R x n) := by
  classical
  have h := exists_bound xs R
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

end BusyBeaver196.Finite
