module

public import Foundation.FirstOrder.Syntax.Classical.Rew

/-!
Finite expansions for the existential fragment of Foundation's exact NNF
formula syntax. An existential expansion is a finite list of actual witness
terms and recursively typed expansions of the corresponding instances.

This module implements the merge step in herbrand-cut-free-route.txt, Section 3.
It does not assume or implement extraction from an LK derivation.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- Evidence that an NNF formula has no universal-quantifier constructor. -/
inductive ExistentialOnly (L : Language) : {n : Nat} → Semiproposition L n → Prop
  | verum {n} : ExistentialOnly L (Semiformula.verum : Semiproposition L n)
  | falsum {n} : ExistentialOnly L (Semiformula.falsum : Semiproposition L n)
  | rel {n k} (r : L.Rel k) (ts : Fin k → SyntacticSemiterm L n) :
      ExistentialOnly L (.rel r ts)
  | nrel {n k} (r : L.Rel k) (ts : Fin k → SyntacticSemiterm L n) :
      ExistentialOnly L (.nrel r ts)
  | and {n} {A B : Semiproposition L n} :
      ExistentialOnly L A → ExistentialOnly L B → ExistentialOnly L (.and A B)
  | or {n} {A B : Semiproposition L n} :
      ExistentialOnly L A → ExistentialOnly L B → ExistentialOnly L (.or A B)
  | exs {n} {A : Semiproposition L (n + 1)} :
      ExistentialOnly L A → ExistentialOnly L (.exs A)

/-- Quantifier-free readings retain the original relation symbols and terms. -/
inductive QfFormula (L : Language) : Type _
  | verum : QfFormula L
  | falsum : QfFormula L
  | rel {k} (r : L.Rel k) (ts : Fin k → SyntacticTerm L) : QfFormula L
  | nrel {k} (r : L.Rel k) (ts : Fin k → SyntacticTerm L) : QfFormula L
  | and (A B : QfFormula L) : QfFormula L
  | or (A B : QfFormula L) : QfFormula L

/-- Each reading is also a formula of the original Foundation language. -/
def QfFormula.toFormula : QfFormula L → Proposition L
  | .verum => .verum
  | .falsum => .falsum
  | .rel r ts => .rel r ts
  | .nrel r ts => .nrel r ts
  | .and A B => .and A.toFormula B.toFormula
  | .or A B => .or A.toFormula B.toFormula

/-- A truth assignment is attached to an atom, not to a proof occurrence. -/
abbrev AtomValuation (L : Language) :=
  (k : Nat) → L.Rel k → (Fin k → SyntacticTerm L) → Bool

/-- Boolean-valuation semantics, expressed as a proposition for proof use. -/
def QfFormula.holds (v : AtomValuation L) : QfFormula L → Prop
  | .verum => True
  | .falsum => False
  | .rel (k := k) r ts => v k r ts = true
  | .nrel (k := k) r ts => v k r ts = false
  | .and A B => A.holds v ∧ B.holds v
  | .or A B => A.holds v ∨ B.holds v

/-- Substitute the actual witness for the sole bound variable. -/
abbrev instantiate (A : Semiproposition L 1) (t : SyntacticTerm L) : Proposition L :=
  Semiformula.subst A (fun _ : Fin 1 => t)

/--
A finite typed expansion. The two existential constructors are the empty and
cons cases of a witness list. The empty case retains the body's fragment
check, so an unvisited branch cannot hide a universal quantifier.
-/
inductive Expansion (L : Language) : Proposition L → Type _
  | verum : Expansion L .verum
  | falsum : Expansion L .falsum
  | rel {k} (r : L.Rel k) (ts : Fin k → SyntacticTerm L) : Expansion L (.rel r ts)
  | nrel {k} (r : L.Rel k) (ts : Fin k → SyntacticTerm L) : Expansion L (.nrel r ts)
  | and {A B : Proposition L} (left : Expansion L A) (right : Expansion L B) :
      Expansion L (.and A B)
  | or {A B : Proposition L} (left : Expansion L A) (right : Expansion L B) :
      Expansion L (.or A B)
  | exsNil {A : Semiproposition L 1} (body : ExistentialOnly L A) :
      Expansion L (.exs A)
  | exsCons {A : Semiproposition L 1} (witness : SyntacticTerm L)
      (head : Expansion L (instantiate A witness)) (tail : Expansion L (.exs A)) :
      Expansion L (.exs A)

namespace Expansion

/-- Read existential witness lists as finite disjunctions; the empty list is false. -/
def reading {A : Proposition L} (e : Expansion L A) : QfFormula L :=
  match e with
  | .verum => .verum
  | .falsum => .falsum
  | .rel r ts => .rel r ts
  | .nrel r ts => .nrel r ts
  | .and left right => .and left.reading right.reading
  | .or left right => .or left.reading right.reading
  | .exsNil _ => .falsum
  | .exsCons _ head tail => .or head.reading tail.reading

/-- Truth of the finite quantifier-free reading at a fixed atomic assignment. -/
abbrev holds (v : AtomValuation L) {A : Proposition L} (e : Expansion L A) : Prop :=
  e.reading.holds v

/-- Every expansion is indexed by a formula of the stated existential fragment. -/
theorem existential_only {A : Proposition L} (e : Expansion L A) :
    ExistentialOnly L A := by
  induction e with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r ts => exact .rel r ts
  | nrel r ts => exact .nrel r ts
  | and left right ihLeft ihRight => exact .and ihLeft ihRight
  | or left right ihLeft ihRight => exact .or ihLeft ihRight
  | exsNil body => exact .exs body
  | exsCons witness head tail ihHead ihTail => exact ihTail

/--
Merge expansions of the very same source formula. At a connective merge
componentwise. At an existential concatenate the two witness lists, retaining
every witness and its instance proof unchanged.
-/
def merge {A : Proposition L} (left right : Expansion L A) : Expansion L A :=
  match left, right with
  | .verum, .verum => .verum
  | .falsum, .falsum => .falsum
  | .rel r ts, .rel _ _ => .rel r ts
  | .nrel r ts, .nrel _ _ => .nrel r ts
  | .and a b, .and c d => .and (merge a c) (merge b d)
  | .or a b, .or c d => .or (merge a c) (merge b d)
  | .exsNil _, other => other
  | .exsCons t head tail, other => .exsCons t head (merge tail other)
termination_by structural left

/--
Either input reading implies the merged reading, at every Boolean valuation
of the original atoms. No independence or injectivity of atoms is required.
-/
theorem merge_dominates {A : Proposition L} (left right : Expansion L A)
    (v : AtomValuation L) :
    (left.holds v ∨ right.holds v) → (merge left right).holds v := by
  induction left with
  | verum =>
      cases right
      exact fun _ => True.intro
  | falsum =>
      cases right
      exact fun h => h.elim id id
  | rel r ts =>
      cases right
      exact fun h => h.elim id id
  | nrel r ts =>
      cases right
      exact fun h => h.elim id id
  | and a b ihA ihB =>
      cases right with
      | and c d =>
          change ((a.holds v ∧ b.holds v) ∨ (c.holds v ∧ d.holds v)) →
            ((merge a c).holds v ∧ (merge b d).holds v)
          intro h
          rcases h with h | h
          · exact ⟨ihA c (Or.inl h.1), ihB d (Or.inl h.2)⟩
          · exact ⟨ihA c (Or.inr h.1), ihB d (Or.inr h.2)⟩
  | or a b ihA ihB =>
      cases right with
      | or c d =>
          change ((a.holds v ∨ b.holds v) ∨ (c.holds v ∨ d.holds v)) →
            ((merge a c).holds v ∨ (merge b d).holds v)
          intro h
          rcases h with (h | h) | (h | h)
          · exact Or.inl (ihA c (Or.inl h))
          · exact Or.inr (ihB d (Or.inl h))
          · exact Or.inl (ihA c (Or.inr h))
          · exact Or.inr (ihB d (Or.inr h))
  | exsNil body =>
      change (False ∨ right.holds v) → right.holds v
      exact fun h => h.elim False.elim id
  | exsCons witness head tail ihHead ihTail =>
      change ((head.holds v ∨ tail.holds v) ∨ right.holds v) →
        (head.holds v ∨ (merge tail right).holds v)
      intro h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (ihTail right (Or.inl h))
      · exact Or.inr (ihTail right (Or.inr h))

end Expansion
end PRA243.Herbrand
