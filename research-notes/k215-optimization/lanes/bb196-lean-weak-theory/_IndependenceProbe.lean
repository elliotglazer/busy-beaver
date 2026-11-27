/- Transient exact-declaration probe. Not a frozen target or production file. -/
module
public import _OmegaProbe
public import PA196.Independence
@[expose] public section

namespace WeakArithmeticBB196
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic

/-- Derivability in the explicit weak theory implies derivability in PA. -/
theorem proof_in_peano {φ : ArithmeticSentence} (h : theory ⊢ φ) :
    M6.PA.theory ⊢ φ :=
  weaker_than_peano.wk h

/-- The published PA196 negative sentence remains unprovable in B. -/
theorem nonhalting_unprovable : theory ⊬ PA196.Arithmetic.nonhaltingSentence := by
  intro h
  exact PA196.Arithmetic.nonhalting_unprovable (proof_in_peano h)

/-- The published PA196 positive sentence remains unprovable in B. -/
theorem halting_unprovable : theory ⊬ PA196.Arithmetic.haltingSentence := by
  intro h
  exact PA196.Arithmetic.halting_unprovable (proof_in_peano h)

/-- Negating the negative sentence also remains unprovable in B. -/
theorem nonhalting_irrefutable :
    theory ⊬ ∼PA196.Arithmetic.nonhaltingSentence := by
  intro h
  exact PA196.Arithmetic.nonhalting_irrefutable (proof_in_peano h)

end WeakArithmeticBB196
#print axioms WeakArithmeticBB196.nonhalting_unprovable
#print axioms WeakArithmeticBB196.halting_unprovable
#print axioms WeakArithmeticBB196.nonhalting_irrefutable
