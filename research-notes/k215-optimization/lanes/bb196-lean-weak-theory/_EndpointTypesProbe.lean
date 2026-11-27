/- Transient type-only review probe. No theorem, axiom, or target is declared. -/
module
import _OmegaProbe
import DefinitionsProposal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

#check ((∀ k : Nat,
  WeakArithmeticBB196.theory ⊬ BusyBeaver196.upperBoundSentence k) : Prop)

#check ((∀ k : Nat,
  WeakArithmeticBB196.theory ⊬ BusyBeaver196.valueSentence k) : Prop)

#check ((∃ k : Nat,
  (Nat↓[ℒₒᵣ] ⊧ BusyBeaver196.valueSentence k) ∧
  (WeakArithmeticBB196.theory ⊬ BusyBeaver196.valueSentence k) ∧
  (WeakArithmeticBB196.theory ⊬ ∼BusyBeaver196.valueSentence k)) : Prop)
