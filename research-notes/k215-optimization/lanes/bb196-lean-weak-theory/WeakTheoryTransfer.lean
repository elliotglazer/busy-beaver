module
public import _OmegaProbe
public section

namespace WeakArithmeticBB196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

/-- The checked theory inclusion transfers an unprovability result from PA. -/
theorem unprovable_of_peano_unprovable {φ : ArithmeticSentence}
    (h : M6.PA.theory ⊬ φ) : theory ⊬ φ := by
  intro hp
  exact h (weaker_than_peano.wk hp)

/-- Standard truth prevents a proof of negation in the explicit weak theory. -/
theorem irrefutable_of_standard_truth {φ : ArithmeticSentence}
    (h : Nat↓[ℒₒᵣ] ⊧ φ) : theory ⊬ ∼φ := by
  intro hp
  have hpa : M6.PA.theory ⊢ ∼φ := weaker_than_peano.wk hp
  have hn := consequence_iff.mp (Theory.Proof.sound hpa) Nat inferInstance
  exact (Semantics.Not.models_not.mp hn) h

end WeakArithmeticBB196
