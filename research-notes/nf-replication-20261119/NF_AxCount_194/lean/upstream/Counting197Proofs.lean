module
public import C197Search
public import Counting198Proofs
@[expose] public section
namespace Counting197
private theorem run_sound (w : List NF192.ProofSearch.Command) (s : C197.State)
    (hs : s.Sound) : (C197.run w s).Sound := by
  induction w generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih _ (C197.step_sound c s hs)
/-- A conclusion has a proof word for the new command machine exactly when
    it is derivable in the original ten-row calculus. -/
theorem builds_iff_original_derivation (x : Nat) :
    (∃ w, C197.Builds x w) ↔ C201.Deriv x := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨c,hc⟩ := hw 0 [] 0
    have hs : (C197.State.mk 0 [] 0 0).Sound :=
      ⟨C200.deriv_zero, by simp, C200.deriv_zero⟩
    have h := run_sound w _ hs
    rw [hc] at h
    exact (C200.deriv_iff_reference x).mp h.1
  · intro h
    exact C197.deriv_buildable ((C200.deriv_iff_reference x).mpr h)

/-- Every conclusion buildable by the 197-state proof search is buildable by the
198-state search, and every 198-state conclusion has a 197-state proof word. -/
theorem same_buildable_conclusions (x : Nat) :
    (∃ w, C197.Builds x w) ↔ ∃ w, C198.Builds x w :=
  (builds_iff_original_derivation x).trans (Counting198.builds_iff_original_derivation x).symm

theorem same_buildable_conclusions_199 (x : Nat) :
    (∃ w, C197.Builds x w) ↔ ∃ w, C200.Builds x w :=
  (same_buildable_conclusions x).trans (Counting198.same_buildable_conclusions x)
end Counting197
#print axioms Counting197.same_buildable_conclusions
#print axioms Counting197.same_buildable_conclusions_199
#print axioms Counting197.builds_iff_original_derivation
