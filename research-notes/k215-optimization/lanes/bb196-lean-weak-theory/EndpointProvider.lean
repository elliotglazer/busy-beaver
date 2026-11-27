module
public import WeakTheoryTransfer
public import LiteralBound
public import StandardMeaning
public import PA196.Independence
public section

/-! Ordinary providers for the three author-approved endpoint signatures.
This module imports proof dependencies, never the quarantined targets.
The provider namespace avoids defining the frozen target names prematurely. -/
namespace WeakArithmeticBB196.Provider
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

private theorem peano_no_upper_bound (k : Nat) :
    M6.PA.theory ⊬ BusyBeaver196.upperBoundSentence k := by
  intro h
  exact PA196.Arithmetic.nonhalting_unprovable
    (BusyBeaver196.pa_proves_upperBound_nonhalting k ⨀ h)

theorem no_upper_bound (k : Nat) :
    theory ⊬ BusyBeaver196.upperBoundSentence k :=
  unprovable_of_peano_unprovable (peano_no_upper_bound k)

theorem no_value (k : Nat) :
    theory ⊬ BusyBeaver196.valueSentence k := by
  apply unprovable_of_peano_unprovable
  intro h
  exact peano_no_upper_bound k
    (BusyBeaver196.pa_proves_value_upperBound k ⨀ h)

theorem true_value_independent :
    ∃ k : Nat,
      (Nat↓[ℒₒᵣ] ⊧ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ ∼BusyBeaver196.valueSentence k) := by
  obtain ⟨k, hk⟩ := BusyBeaver196.StandardMeaning.exists_true_value
  exact ⟨k, hk, no_value k, irrefutable_of_standard_truth hk⟩

end WeakArithmeticBB196.Provider
