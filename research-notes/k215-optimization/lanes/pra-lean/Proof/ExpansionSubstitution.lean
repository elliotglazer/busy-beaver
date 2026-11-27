module

public import Champion.PRA243.Proof.ReadingSubstitution
public import Champion.PRA243.Proof.SequentExpansion

/-!
Typed transport of finite expansions under free-variable substitution. Each
existential witness is rewritten, its body uses the lifted substitution, and
the instantiated head is transported by the exact Foundation substitution law.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Free substitution commutes with witness instantiation using the lifted body map. -/
theorem substFree_instantiate (sigma : Nat → SyntacticTerm L)
    (A : Semiproposition L 1) (t : SyntacticTerm L) :
    Semiformula.rewAux (Rew.rewrite sigma) (instantiate A t) =
      instantiate (Semiformula.rewAux (Rew.rewrite sigma).q A) (Rew.rewrite sigma t) := by
  have app_eq {n m : Nat} (rho : Rew L Nat n Nat m) (B : Semiproposition L n) :
      Rewriting.app rho B = Semiformula.rewAux rho B := by
    rfl
  have singleton_eq (u : SyntacticTerm L) :
      (![u] : Fin 1 → SyntacticTerm L) = fun _ => u := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  simpa only [instantiate_eq_lk, Rew.q_rewrite, app_eq, singleton_eq] using
    (LawfulSyntacticRewriting.rewrite_subst_eq (S := Semiproposition L) sigma t A)

namespace Expansion

/-- Transport only the source-formula index of an expansion. -/
def cast {A B : Proposition L} (h : A = B) (e : Expansion L A) : Expansion L B :=
  h ▸ e

/-- Formula-index transport leaves the finite reading unchanged. -/
theorem cast_reading {A B : Proposition L} (h : A = B) (e : Expansion L A) :
    (cast h e).reading = e.reading := by
  cases h
  rfl

/-- Rewrite every witness and atom while retaining the exact rewritten formula index. -/
def substFree (sigma : Nat → SyntacticTerm L) {A : Proposition L}
    (e : Expansion L A) : Expansion L (Semiformula.rewAux (Rew.rewrite sigma) A) :=
  match e with
  | .verum => .verum
  | .falsum => .falsum
  | .rel r ts => .rel r (fun i => Rew.rewrite sigma (ts i))
  | .nrel r ts => .nrel r (fun i => Rew.rewrite sigma (ts i))
  | .and left right => .and (substFree sigma left) (substFree sigma right)
  | .or left right => .or (substFree sigma left) (substFree sigma right)
  | .exsNil hA => .exsNil (hA.rewAux (Rew.rewrite sigma).q)
  | .exsCons (A := A) t head tail =>
      .exsCons (Rew.rewrite sigma t)
        (cast (substFree_instantiate sigma A t) (substFree sigma head))
        (substFree sigma tail)
termination_by structural e

/-- Typed witness transport has exactly the previously verified rewritten reading. -/
theorem substFree_reading (sigma : Nat → SyntacticTerm L)
    {A : Proposition L} (e : Expansion L A) :
    (substFree sigma e).reading = QfFormula.rew (Rew.rewrite sigma) e.reading := by
  induction e with
  | verum => rfl
  | falsum => rfl
  | rel r ts => rfl
  | nrel r ts => rfl
  | and left right ihLeft ihRight =>
      exact congr (congrArg QfFormula.and ihLeft) ihRight
  | or left right ihLeft ihRight =>
      exact congr (congrArg QfFormula.or ihLeft) ihRight
  | exsNil hA => rfl
  | @exsCons A t head tail ihHead ihTail =>
      change QfFormula.or
        (cast (substFree_instantiate sigma A t) (substFree sigma head)).reading
        (substFree sigma tail).reading =
          QfFormula.or (QfFormula.rew (Rew.rewrite sigma) head.reading)
            (QfFormula.rew (Rew.rewrite sigma) tail.reading)
      rw [cast_reading, ihHead, ihTail]

/-- The transformed expansion is evaluated by the exact pulled-back atom valuation. -/
theorem substFree_holds (sigma : Nat → SyntacticTerm L)
    {A : Proposition L} (e : Expansion L A) (v : AtomValuation L) :
    (substFree sigma e).holds v ↔
      e.holds (AtomValuation.pullback (Rew.rewrite sigma) v) := by
  change (substFree sigma e).reading.holds v ↔
    e.reading.holds (AtomValuation.pullback (Rew.rewrite sigma) v)
  rw [substFree_reading]
  exact QfFormula.rew_holds (Rew.rewrite sigma) e.reading v

end Expansion

namespace ContextExpansion

/-- Rewrite every occurrence of a finite context, preserving its exact mapped list index. -/
def substFree (sigma : Nat → SyntacticTerm L) {xs : List (Proposition L)}
    (e : ContextExpansion L xs) :
    ContextExpansion L (xs.map (Semiformula.rewAux (Rew.rewrite sigma))) :=
  match e with
  | .nil => .nil
  | .cons head tail => .cons (Expansion.substFree sigma head) (substFree sigma tail)
termination_by structural e

/-- Context substitution uses the same pulled-back valuation at every occurrence. -/
theorem substFree_holds (sigma : Nat → SyntacticTerm L)
    {xs : List (Proposition L)} (e : ContextExpansion L xs) (v : AtomValuation L) :
    (substFree sigma e).holds v ↔
      e.holds (AtomValuation.pullback (Rew.rewrite sigma) v) := by
  induction e with
  | nil => rfl
  | cons head tail ih => exact or_congr (Expansion.substFree_holds sigma head v) ih

/-- Typed substitution preserves validity of the actual extracted context. -/
theorem substFree_valid (sigma : Nat → SyntacticTerm L)
    {xs : List (Proposition L)} (e : ContextExpansion L xs) (h : e.valid) :
    (substFree sigma e).valid := by
  intro v
  exact (substFree_holds sigma e v).mpr
    (h (AtomValuation.pullback (Rew.rewrite sigma) v))

end ContextExpansion
end PRA243.Herbrand
