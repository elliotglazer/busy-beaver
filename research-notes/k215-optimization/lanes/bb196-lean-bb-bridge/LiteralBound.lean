module
public import LiteralBinding
public import PA196.Arithmetic.Truth
@[expose] public section

/-! The internal PA bridge for each standard numerical BB bound.
The approved sentence definitions are imported unchanged. -/
namespace BusyBeaver196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
attribute [local irreducible] traceFormula stepFormula PA.StepFormula.formula

section Models
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PA.theory]

lemma literal_within_model (k : Nat) :
    (V ⊧/![] (haltsWithinSentence literalMachine k)) ↔
      ∃ n : V, n < ((k+1 : Nat) : V) ∧
        ∃ qs ls rs, LiteralFinite.modelTrace n qs ls rs := by
  have hf (v : Fin 1 → V) : (V ⊧/v (traceFormula literalMachine)) ↔
      ∃ qs ls rs, LiteralFinite.modelTrace (v 0) qs ls rs := by
    have hv : v=![v 0] := by simp [funext_iff,Fin.forall_fin_succ]
    rw [hv]
    exact literal_traceFormula_model (V:=V) (v 0)
  simp [haltsWithinSentence,hf,numeral_eq_natCast]

/-- A bound by a standard numeral admits only a standard finite trace, even
when the ambient model and its sequence codes are nonstandard. -/
lemma no_literal_within_model (k : Nat) :
    ¬ (V ⊧/![] (haltsWithinSentence literalMachine k)) := by
  rw [literal_within_model]
  rintro ⟨n,hn,qs,ls,rs,ht⟩
  have hn' : n < ORingStructure.numeral (k+1) := by
    simpa only [numeral_eq_natCast] using hn
  obtain ⟨j,_,he⟩ := iff_lt_numeral_exists_numeral.mp hn'
  have he' : n=(j : V) := by simpa only [numeral_eq_natCast] using he
  rw [he'] at ht
  have hrun := LiteralFinite.finite_trace_halts j qs ls rs ht
  apply (PA.HaltingFormula.nonhaltingSentence_iff.mp PA196.Arithmetic.nonhalting_true)
  exact PA.NatTape.blank_halts_iff.mp hrun

end Models

/-- This is a scheme indexed by external standard k, not a PA proof of a
universally quantified internal nonhalting assertion. -/
theorem pa_proves_not_literalWithin (k : Nat) :
    M6.PA.theory ⊢ ∼(haltsWithinSentence literalMachine k) := by
  apply Arithmetic.complete.{0} M6.PA.theory _
  intro V _ _
  simpa [models_iff,Semiformula.Realize,Semiformula.Evalb] using
    (no_literal_within_model (V:=V) k)

theorem pa_proves_upperBound_clause (k : Nat) :
    M6.PA.theory ⊢ upperBoundSentence k 🡒
      (haltsSentence literalMachine 🡒 haltsWithinSentence literalMachine k) :=
  left_Conj'_intro (mem_allMachines literalMachine)
    (fun m => haltsSentence m 🡒 haltsWithinSentence m k)

/-- The actual object-PA implication to the published PA196 nonhalting sentence.
It consumes the internal published-halting-to-generic-halting binding. -/
theorem pa_proves_upperBound_nonhalting (k : Nat) :
    M6.PA.theory ⊢ upperBoundSentence k 🡒 PA196.Arithmetic.nonhaltingSentence := by
  have hcl := pa_proves_upperBound_clause k
  have hNW := pa_proves_not_literalWithin k
  exact C_trans (C_swap (C_trans hcl CCCNN) ⨀ hNW)
    (contra pa_proves_publishedHalting_literalHalting)

theorem pa_proves_value_upperBound (k : Nat) :
    M6.PA.theory ⊢ valueSentence k 🡒 upperBoundSentence k := by
  cases k with
  | zero => exact C_id
  | succ k => exact and₁

#print axioms pa_proves_upperBound_nonhalting
#print axioms pa_proves_value_upperBound
end BusyBeaver196

