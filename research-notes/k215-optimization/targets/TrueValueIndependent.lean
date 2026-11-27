module
public import _OmegaProbe
public import DefinitionsProposal
public import EndpointProvider
public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

namespace WeakArithmeticBB196

theorem true_value_independent :
    ∃ k : Nat,
      (Nat↓[ℒₒᵣ] ⊧ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ BusyBeaver196.valueSentence k) ∧
      (theory ⊬ ∼BusyBeaver196.valueSentence k) := by
  exact Provider.true_value_independent

end WeakArithmeticBB196
