module
public import LiteralBinding
@[expose] public section
namespace BusyBeaver196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic
open PA196.Arithmetic.Machine.Exact
attribute [local irreducible] traceFormula stepFormula PA.StepFormula.formula
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* PA.theory]

lemma literal_within_model_probe (k : Nat) :
    (V ⊧/![] (haltsWithinSentence literalMachine k)) ↔
      ∃ n : V, n < ((k+1 : Nat) : V) ∧
        ∃ qs ls rs, LiteralFinite.modelTrace n qs ls rs := by
  have hf (v : Fin 1 → V) : (V ⊧/v (traceFormula literalMachine)) ↔
      ∃ qs ls rs, LiteralFinite.modelTrace (v 0) qs ls rs := by
    have hv : v=![v 0] := by simp [funext_iff,Fin.forall_fin_succ]
    rw [hv]
    exact literal_traceFormula_model (V:=V) (v 0)
  simp [haltsWithinSentence,hf,numeral_eq_natCast]


#print axioms literal_within_model_probe
end BusyBeaver196

