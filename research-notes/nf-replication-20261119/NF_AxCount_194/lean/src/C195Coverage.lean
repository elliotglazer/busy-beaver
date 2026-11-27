module
public import C195Search
public import Counting197Proofs
@[expose] public section
namespace Counting195
private theorem run_sound (w : List NF192.ProofSearch.Command) (s : C195.State)
    (hs : s.Sound) : (C195.run w s).Sound := by
  induction w generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih _ (C195.step_sound c s hs)
/-- A conclusion has a proof word for the new command machine exactly when
    it is derivable in the original ten-row calculus. -/
theorem builds_iff_original_derivation (x : Nat) :
    (∃ w, C195.Builds x w) ↔ C201.Deriv x := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨c,hc⟩ := hw 0 [] 0
    have hs : (C195.State.mk 0 [] 0 0).Sound :=
      ⟨C200.deriv_zero, by simp, C200.deriv_zero⟩
    have h := run_sound w _ hs
    rw [hc] at h
    exact (C200.deriv_iff_reference x).mp h.1
  · intro h
    exact C195.deriv_buildable ((C200.deriv_iff_reference x).mpr h)

theorem same_buildable_conclusions_196 (x : Nat) :
    (∃ w, C195.Builds x w) ↔ ∃ w, C197.Builds x w :=
  (builds_iff_original_derivation x).trans (Counting197.builds_iff_original_derivation x).symm

theorem same_buildable_conclusions_199 (x : Nat) :
    (∃ w, C195.Builds x w) ↔ ∃ w, C200.Builds x w :=
  (builds_iff_original_derivation x).trans
    (Counting197.builds_iff_original_derivation x).symm |>.trans
      (Counting197.same_buildable_conclusions_199 x)

end Counting195
#print axioms Counting195.same_buildable_conclusions_199
#print axioms Counting195.same_buildable_conclusions_196
