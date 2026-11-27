/- Transient exact-declaration elaboration probe. Not a frozen target. -/
module
public import Foundation.FirstOrder.Arithmetic.Q.Basic
public import Foundation.FirstOrder.Arithmetic.Exponential.Log
public import M6PA.Theory
@[expose] public section

namespace WeakArithmeticBB196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def omegaOneSentence : ArithmeticSentence :=
  “∀ x, ∃ l, ∃ y, !logDef l x ∧ !exponentialDef (l * l) y”

def theory : ArithmeticTheory :=
  (RobinsonQ ∪
    InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0)) ∪
    {omegaOneSentence}

private theorem omega_one_valid (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* M6.PA.theory] : V↓[ℒₒᵣ] ⊧ omegaOneSentence := by
  have h : ∀ x : V, ∃ l y : V, l = log x ∧ Exponential (l * l) y := by
    intro x
    obtain ⟨y, hy⟩ := Exponential.range_exists ((log x) * (log x))
    exact ⟨log x, y, rfl, hy⟩
  simpa [omegaOneSentence, models_iff] using h

theorem peano_proves_omega_one : M6.PA.theory ⊢ omegaOneSentence := by
  apply Arithmetic.complete.{0} M6.PA.theory omegaOneSentence
  intro V _ _
  exact omega_one_valid V

theorem weaker_than_peano : theory ⪯ M6.PA.theory := by
  apply WeakerThan.ofAxm!
  intro φ hφ
  change (φ ∈ (RobinsonQ ∪
    InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0)) ∪
    {omegaOneSentence}) at hφ
  rcases hφ with (hq | hi) | ho
  · have hQ : RobinsonQ ⪯ M6.PA.theory :=
      WeakerThan.trans (inferInstance : RobinsonQ ⪯ PeanoMinus)
        (inferInstance : PeanoMinus ⪯ M6.PA.theory)
    exact hQ.wk (Axiomatized.by_axm hq)
  · obtain ⟨ψ, _, rfl⟩ := hi
    apply Axiomatized.by_axm
    exact Or.inr ⟨ψ, Set.mem_univ ψ, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp ho
    exact peano_proves_omega_one

end WeakArithmeticBB196
#print axioms WeakArithmeticBB196.peano_proves_omega_one
#print axioms WeakArithmeticBB196.weaker_than_peano
