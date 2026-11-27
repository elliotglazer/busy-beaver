module
public import GenericTape
public import FiniteBound
@[expose] public section

/-! Standard meaning and existence of the least all-machine bound. No
numerical value is computed and no internal provability is inferred. -/
namespace BusyBeaver196.StandardMeaning
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private lemma trace_eval (m : Machine) (v : Fin 1 → Nat) :
    (Nat ⊧/v (traceFormula m)) ↔ Tape.haltsAt m (v 0) := by
  have hv : v = ![v 0] := by simp [funext_iff,Fin.forall_fin_succ]
  rw [hv]
  exact (Standard.traceFormula_iff_haltsAt m (v 0)).trans (Tape.haltsAt_iff m (v 0))

theorem haltsSentence_iff (m : Machine) :
    (Nat↓[ℒₒᵣ] ⊧ haltsSentence m) ↔ ∃ n, Tape.haltsAt m n := by
  simp [models_iff,haltsSentence,trace_eval]

theorem haltsWithinSentence_iff (m : Machine) (k : Nat) :
    (Nat↓[ℒₒᵣ] ⊧ haltsWithinSentence m k) ↔ ∃ n ≤ k, Tape.haltsAt m n := by
  simp [models_iff,haltsWithinSentence,trace_eval,numeral_eq_natCast,Nat.lt_succ_iff]

/-- The arithmetic sentence ranges over every literal transition table. -/
theorem upperBoundSentence_iff (k : Nat) :
    (Nat↓[ℒₒᵣ] ⊧ upperBoundSentence k) ↔
      ∀ m : Machine, (∃ n, Tape.haltsAt m n) → ∃ n ≤ k, Tape.haltsAt m n := by
  simp only [upperBoundSentence,Semantics.models_list_conj',
    Semantics.Imp.models_imply,haltsSentence_iff,haltsWithinSentence_iff,
    mem_allMachines,true_implies]

-- Keep the enormous finite table family symbolic during theorem application.
attribute [local irreducible] allMachines upperBoundSentence

/-- A true exact-value sentence exists by finiteness; this provides no
algorithm for computing its numeral or proof of the sentence in arithmetic. -/
theorem exists_true_value : ∃ k : Nat, Nat↓[ℒₒᵣ] ⊧ valueSentence k := by
  obtain ⟨k,hk,hmin⟩ := Finite.exists_least_bound allMachines Tape.haltsAt
  have hbound : Nat↓[ℒₒᵣ] ⊧ upperBoundSentence k :=
    (upperBoundSentence_iff k).mpr (fun m => hk m (mem_allMachines m))
  have hsmaller (j : Nat) (hj : j < k) : ¬(Nat↓[ℒₒᵣ] ⊧ upperBoundSentence j) := by
    intro h
    apply hmin j hj
    intro m _ hm
    exact (upperBoundSentence_iff j).mp h m hm
  cases k with
  | zero => exact ⟨0,hbound⟩
  | succ k =>
    refine ⟨k+1,?_⟩
    change Nat↓[ℒₒᵣ] ⊧ upperBoundSentence (k+1) ⋏ ∼upperBoundSentence k
    exact Semantics.And.models_and.mpr
      ⟨hbound,Semantics.Not.models_not.mpr (hsmaller k (Nat.lt_succ_self k))⟩

end BusyBeaver196.StandardMeaning
