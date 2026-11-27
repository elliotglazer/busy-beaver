module
public import C198Search
public import C200Search
@[expose] public section
namespace Counting198
private theorem run_sound (w : List NF192.ProofSearch.Command) (s : C198.State)
    (hs : s.Sound) : (C198.run w s).Sound := by
  induction w generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih _ (C198.step_sound c s hs)
private theorem old_run_sound (w : List NF192.ProofSearch.Command) (s : C200.State)
    (hs : s.Sound) : (C200.run w s).Sound := by
  induction w generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih _ (C200.step_sound c s hs)

/-- A conclusion has a proof word for the new command machine exactly when
    it is derivable in the original ten-row calculus. -/
theorem builds_iff_original_derivation (x : Nat) :
    (∃ w, C198.Builds x w) ↔ C201.Deriv x := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨c,hc⟩ := hw 0 [] 0
    have hs : (C198.State.mk 0 [] 0 0).Sound :=
      ⟨C200.deriv_zero, by simp, C200.deriv_zero⟩
    have h := run_sound w _ hs
    rw [hc] at h
    exact (C200.deriv_iff_reference x).mp h.1
  · intro h
    exact C198.deriv_buildable ((C200.deriv_iff_reference x).mpr h)

/-- Both versions build exactly the same conclusions using proof words. -/
theorem same_buildable_conclusions (x : Nat) :
    (∃ w, C198.Builds x w) ↔ ∃ w, C200.Builds x w := by
  rw [builds_iff_original_derivation, ← C200.deriv_iff_reference]
  constructor
  · exact C200.deriv_buildable
  · rintro ⟨w,hw⟩
    obtain ⟨c,hc⟩ := hw 0 [] 0
    have hs : (C200.State.mk 0 [] 0 0).Sound :=
      ⟨C200.deriv_zero, by simp, C200.deriv_zero⟩
    have h := old_run_sound w _ hs
    rw [hc] at h
    exact h.1
end Counting198
#print axioms Counting198.same_buildable_conclusions
#print axioms Counting198.builds_iff_original_derivation
