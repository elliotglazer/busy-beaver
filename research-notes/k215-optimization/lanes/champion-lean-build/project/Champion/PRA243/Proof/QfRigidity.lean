module

public import Champion.PRA243.Proof.ReadingSubstitution

/-!
Quantifier-free rigidity for the actual finite expansion syntax. This is the
matrix base case of indexed-tuple-extraction-source.txt, Section 4. The
predicate inspects all eight original NNF constructors; both quantifiers
are excluded, without interpreting or replacing a quantified formula.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Literal absence of both quantifier constructors in the original syntax. -/
def QuantifierFree {xi : Type*} {n : Nat} : Semiformula L xi n → Prop
  | .verum => True
  | .falsum => True
  | .rel _ _ => True
  | .nrel _ _ => True
  | .and A B => QuantifierFree A ∧ QuantifierFree B
  | .or A B => QuantifierFree A ∧ QuantifierFree B
  | .all _ => False
  | .exs _ => False

namespace QuantifierFree

/-- NNF negation preserves the literal quantifier-free grammar. -/
theorem neg {xi : Type*} {n : Nat} (A : Semiformula L xi n) :
    QuantifierFree A → QuantifierFree (Semiformula.neg A) := by
  induction A with
  | verum => exact fun _ => True.intro
  | falsum => exact fun _ => True.intro
  | rel r ts => exact fun _ => True.intro
  | nrel r ts => exact fun _ => True.intro
  | and A B ihA ihB => exact fun h => ⟨ihA h.1, ihB h.2⟩
  | or A B ihA ihB => exact fun h => ⟨ihA h.1, ihB h.2⟩
  | all A ih => exact fun h => False.elim h
  | exs A ih => exact fun h => False.elim h

/-- Arbitrary term rewriting preserves the grammar, including bound-slot changes. -/
theorem rewAux {xi zeta : Type*} {n : Nat} (A : Semiformula L xi n) :
    ∀ {m : Nat} (rho : Rew L xi n zeta m),
      QuantifierFree A → QuantifierFree (Semiformula.rewAux rho A) := by
  induction A with
  | verum =>
      intro m rho h
      exact True.intro
  | falsum =>
      intro m rho h
      exact True.intro
  | rel r ts =>
      intro m rho h
      exact True.intro
  | nrel r ts =>
      intro m rho h
      exact True.intro
  | and A B ihA ihB =>
      intro m rho h
      exact ⟨ihA rho h.1, ihB rho h.2⟩
  | or A B ihA ihB =>
      intro m rho h
      exact ⟨ihA rho h.1, ihB rho h.2⟩
  | all A ih =>
      intro m rho h
      exact False.elim h
  | exs A ih =>
      intro m rho h
      exact False.elim h

end QuantifierFree

/-- A finite reading embeds into exactly the quantifier-free source grammar. -/
theorem QfFormula.toFormula_quantifierFree (A : QfFormula L) :
    QuantifierFree A.toFormula := by
  induction A with
  | verum => exact True.intro
  | falsum => exact True.intro
  | rel r ts => exact True.intro
  | nrel r ts => exact True.intro
  | and A B ihA ihB => exact ⟨ihA, ihB⟩
  | or A B ihA ihB => exact ⟨ihA, ihB⟩

namespace Expansion

/--
At a quantifier-free matrix an actual typed expansion has exactly the
original reading. Existential-list cases are impossible by the source index.
-/
theorem reading_eq_source {A : Proposition L} (e : Expansion L A) :
    QuantifierFree A → e.reading.toFormula = A := by
  induction e with
  | verum => exact fun _ => rfl
  | falsum => exact fun _ => rfl
  | rel r ts => exact fun _ => rfl
  | nrel r ts => exact fun _ => rfl
  | and left right ihLeft ihRight =>
      intro h
      exact congr (congrArg Semiformula.and (ihLeft h.1)) (ihRight h.2)
  | or left right ihLeft ihRight =>
      intro h
      exact congr (congrArg Semiformula.or (ihLeft h.1)) (ihRight h.2)
  | exsNil body => exact fun h => False.elim h
  | exsCons witness head tail ihHead ihTail => exact fun h => False.elim h

/-- Rewriting the reading preserves the exact rewritten source matrix. -/
theorem rewritten_reading_eq_source {A : Proposition L} (e : Expansion L A)
    (h : QuantifierFree A) (rho : Rew L Nat 0 Nat 0) :
    (QfFormula.rew rho e.reading).toFormula = Semiformula.rewAux rho A := by
  calc
    (QfFormula.rew rho e.reading).toFormula =
        Semiformula.rewAux rho e.reading.toFormula :=
      QfFormula.rew_toFormula rho e.reading
    _ = Semiformula.rewAux rho A :=
      congrArg (Semiformula.rewAux rho) (reading_eq_source e h)

end Expansion
end PRA243.Herbrand
