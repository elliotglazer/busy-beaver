module
public import DefinitionsProposal
public import LiteralFiniteTrace
public import M6PA.Theory
public import Foundation.FirstOrder.Arithmetic.Basic.Model
@[expose] public section

/-! Internal literal binding. This helper compares the exact published halting
sentence with the parameterized one in every PA model, then applies completeness.
No standard-model truth equivalence is used as a substitute for a PA proof.
Provisional implementation awaiting focused compilation; not a frozen endpoint. -/
namespace BusyBeaver196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact

lemma rowFormula_literal (q : WorkingState) (b : Bool) :
    rowFormula literalMachine q b = PA.StepFormula.rowFormula q b := rfl

lemma disjoin_literal (rs : List (WorkingState × Bool)) :
    disjoin literalMachine rs = PA.StepFormula.disjoin rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨q,b⟩
    simp only [disjoin,PA.StepFormula.disjoin,rowFormula_literal,ih]

lemma stepFormula_literal : stepFormula literalMachine = PA.StepFormula.formula :=
  disjoin_literal PA.StepFormula.rows

attribute [local irreducible] PA.StepFormula.formula

section Models
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PA.theory]

private def stepModel (q l r q' l' r' : V) : Prop :=
  V ⊧/![q,l,r,q',l',r'] PA.StepFormula.formula

private lemma step_vector (v : Fin 6 → V) :
    (V ⊧/v PA.StepFormula.formula) ↔
      stepModel (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  unfold stepModel
  have hv : v=![v 0,v 1,v 2,v 3,v 4,v 5] := by
    simp [funext_iff,Fin.forall_fin_succ]
  exact iff_of_eq (congrArg (fun w => V ⊧/w PA.StepFormula.formula) hv)

lemma literal_traceFormula_model (n : V) :
    (V ⊧/![n] (traceFormula literalMachine)) ↔
      ∃ qs ls rs, LiteralFinite.modelTrace n qs ls rs := by
  simp [traceFormula,stepFormula_literal,nth_defined.df,
    LiteralFinite.modelTrace,step_vector,eq_comm,numeral_eq_natCast]

lemma published_halting_model :
    (V ⊧/![] PA.HaltingFormula.traceSentence) ↔
      ∃ n qs ls rs : V, LiteralFinite.modelTrace n qs ls rs := by
  simp [PA.HaltingFormula.traceSentence,nth_defined.df,
    LiteralFinite.modelTrace,step_vector,eq_comm,numeral_eq_natCast]

lemma literal_halting_model :
    (V ⊧/![] (haltsSentence literalMachine)) ↔
      ∃ n qs ls rs : V, LiteralFinite.modelTrace n qs ls rs := by
  have hf (v : Fin 1 → V) : (V ⊧/v (traceFormula literalMachine)) ↔
      ∃ qs ls rs, LiteralFinite.modelTrace (v 0) qs ls rs := by
    have hv : v=![v 0] := by simp [funext_iff,Fin.forall_fin_succ]
    rw [hv]
    exact literal_traceFormula_model (V:=V) (v 0)
  simp [haltsSentence,hf]

/-- The comparison holds in arbitrary PA models, including nonstandard traces
and nonstandard HFS sequence codes. -/
lemma published_halting_iff_literal :
    (V ⊧/![] PA.HaltingFormula.traceSentence) ↔
      (V ⊧/![] (haltsSentence literalMachine)) :=
  (published_halting_model (V:=V)).trans (literal_halting_model (V:=V)).symm

end Models

/-- This is an object-level PA implication in the direction required by the
final contraposition: published halting implies the generic literal instance. -/
theorem pa_proves_publishedHalting_literalHalting :
    M6.PA.theory ⊢ PA.HaltingFormula.traceSentence 🡒 haltsSentence literalMachine := by
  apply Arithmetic.complete.{0} M6.PA.theory _
  intro V _ _
  simp only [models_iff,LogicalConnective.HomClass.map_imply]
  exact (published_halting_iff_literal (V:=V)).mp

#print axioms pa_proves_publishedHalting_literalHalting
end BusyBeaver196



