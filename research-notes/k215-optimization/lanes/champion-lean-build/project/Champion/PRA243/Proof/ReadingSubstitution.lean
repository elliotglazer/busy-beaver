module

public import Champion.PRA243.Proof.ContextExpansion

/-!
Term substitution in finite quantifier-free readings. Pulling valuations back
along the exact term map preserves validity even when distinct atoms collapse.
The final lemma applies this operation to the entire extracted finite context.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Pull a Boolean atom valuation back along the specified term rewriting. -/
def AtomValuation.pullback (rho : Rew L Nat 0 Nat 0) (v : AtomValuation L) :
    AtomValuation L :=
  fun k r ts => v k r (fun i => rho (ts i))

namespace QfFormula

/-- Rewrite the actual terms at every atom while preserving the Boolean syntax. -/
def rew (rho : Rew L Nat 0 Nat 0) : QfFormula L → QfFormula L
  | .verum => .verum
  | .falsum => .falsum
  | .rel r ts => .rel r (fun i => rho (ts i))
  | .nrel r ts => .nrel r (fun i => rho (ts i))
  | .and A B => .and (rew rho A) (rew rho B)
  | .or A B => .or (rew rho A) (rew rho B)

/-- The finite reading map is exactly the original Foundation formula rewriting. -/
theorem rew_toFormula (rho : Rew L Nat 0 Nat 0) (A : QfFormula L) :
    (rew rho A).toFormula = Semiformula.rewAux rho A.toFormula := by
  induction A with
  | verum => rfl
  | falsum => rfl
  | rel r ts => rfl
  | nrel r ts => rfl
  | and A B ihA ihB => exact congr (congrArg Semiformula.and ihA) ihB
  | or A B ihA ihB => exact congr (congrArg Semiformula.or ihA) ihB

/-- Rewriting a reading is evaluated by pulling back the target atom valuation. -/
theorem rew_holds (rho : Rew L Nat 0 Nat 0) (A : QfFormula L) (v : AtomValuation L) :
    (rew rho A).holds v ↔ A.holds (AtomValuation.pullback rho v) := by
  induction A with
  | verum => rfl
  | falsum => rfl
  | rel r ts => rfl
  | nrel r ts => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB

/-- Validity survives any term rewriting, without an injectivity assumption. -/
theorem rew_valid (rho : Rew L Nat 0 Nat 0) (A : QfFormula L)
    (h : ∀ v : AtomValuation L, A.holds v) :
    ∀ v : AtomValuation L, (rew rho A).holds v := by
  intro v
  exact (rew_holds rho A v).mpr (h (AtomValuation.pullback rho v))

end QfFormula

namespace ContextExpansion

/-- Read the finite context as one disjunction, with the empty context false. -/
def reading {xs : List (Proposition L)} (e : ContextExpansion L xs) : QfFormula L :=
  match e with
  | .nil => .falsum
  | .cons head tail => .or head.reading (reading tail)

/-- Combining a context's readings leaves its valuation semantics unchanged. -/
theorem reading_holds {xs : List (Proposition L)} (e : ContextExpansion L xs)
    (v : AtomValuation L) : e.reading.holds v ↔ e.holds v := by
  induction e with
  | nil => rfl
  | cons head tail ih => exact or_congr Iff.rfl ih

/-- Every valid extracted context retains validity after the specified term substitution. -/
theorem rewritten_reading_valid {xs : List (Proposition L)}
    (e : ContextExpansion L xs) (rho : Rew L Nat 0 Nat 0) (h : e.valid) :
    ∀ v : AtomValuation L, (QfFormula.rew rho e.reading).holds v := by
  apply QfFormula.rew_valid
  intro v
  exact (reading_holds e v).mpr (h v)

end ContextExpansion
end PRA243.Herbrand
