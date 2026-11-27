module

public import Champion.PRA243.Proof.OccurrenceAlignment

/-!
The local contraction, disjunction and existential steps of finite cut-free
expansion. These transform actual typed contexts and preserve their readings.
Existential introduction records the exact witness used in the inference.
-/

@[expose] public section

namespace PRA243.Herbrand.ContextExpansion

open FFL.FirstOrder

variable {L : Language}

/-- Merge precisely the two displayed copies of a formula. -/
def contractHead {A : Proposition L} {xs : List (Proposition L)} :
    ContextExpansion L (A :: A :: xs) → ContextExpansion L (A :: xs)
  | .cons a (.cons b tail) => .cons (Expansion.merge a b) tail

/-- A true premise reading remains true after contracting its two copies. -/
theorem contractHead_holds {A : Proposition L} {xs : List (Proposition L)}
    (e : ContextExpansion L (A :: A :: xs)) (v : AtomValuation L)
    (h : e.holds v) : (contractHead e).holds v := by
  cases e with
  | cons a rest =>
      cases rest with
      | cons b tail =>
          change a.holds v ∨ b.holds v ∨ tail.holds v at h
          change (Expansion.merge a b).holds v ∨ tail.holds v
          rcases h with ha | hb | ht
          · exact Or.inl (Expansion.merge_dominates a b v (Or.inl ha))
          · exact Or.inl (Expansion.merge_dominates a b v (Or.inr hb))
          · exact Or.inr ht

/-- Combine the two displayed principal formulas by disjunction. -/
def orHead {A B : Proposition L} {xs : List (Proposition L)} :
    ContextExpansion L (A :: B :: xs) → ContextExpansion L (.or A B :: xs)
  | .cons a (.cons b tail) => .cons (Expansion.or a b) tail

/-- Disjunction introduction preserves the premise reading in both directions. -/
theorem orHead_holds {A B : Proposition L} {xs : List (Proposition L)}
    (e : ContextExpansion L (A :: B :: xs)) (v : AtomValuation L) :
    (orHead e).holds v ↔ e.holds v := by
  cases e with
  | cons a rest =>
      cases rest with
      | cons b tail =>
          change ((a.holds v ∨ b.holds v) ∨ tail.holds v) ↔
            (a.holds v ∨ b.holds v ∨ tail.holds v)
          exact or_assoc

/-- Record the actual witness term and retain the rest of the context unchanged. -/
def existsHead {A : Semiproposition L 1} {xs : List (Proposition L)}
    (hA : ExistentialOnly L A) (t : SyntacticTerm L) :
    ContextExpansion L (instantiate A t :: xs) → ContextExpansion L (.exs A :: xs)
  | .cons a tail => .cons (Expansion.exsCons t a (.exsNil hA)) tail

/-- The singleton witness list reads exactly as its supplied instance. -/
theorem existsHead_holds {A : Semiproposition L 1} {xs : List (Proposition L)}
    (hA : ExistentialOnly L A) (t : SyntacticTerm L)
    (e : ContextExpansion L (instantiate A t :: xs)) (v : AtomValuation L) :
    (existsHead hA t e).holds v ↔ e.holds v := by
  cases e with
  | cons a tail =>
      change ((a.holds v ∨ False) ∨ tail.holds v) ↔
        (a.holds v ∨ tail.holds v)
      exact or_congr (Iff.of_eq (or_false (a.holds v))) Iff.rfl

/-- Contraction remains available when the input occurrences are not at the front. -/
def contract [L.DecidableEq] {A : Proposition L} {xs ys : List (Proposition L)}
    (e : ContextExpansion L xs) (p : xs.Perm (A :: A :: ys)) :
    ContextExpansion L (A :: ys) :=
  contractHead (align (A :: A :: ys) e p)

/-- Ordered or unordered input contexts give the same validity-preserving contraction. -/
theorem contract_valid [L.DecidableEq] {A : Proposition L} {xs ys : List (Proposition L)}
    (e : ContextExpansion L xs) (p : xs.Perm (A :: A :: ys))
    (h : e.valid) : (contract e p).valid := by
  intro v
  apply contractHead_holds
  exact (align_holds (A :: A :: ys) e p v).mpr (h v)

/-- Disjunction introduction preserves validity. -/
theorem orHead_valid {A B : Proposition L} {xs : List (Proposition L)}
    (e : ContextExpansion L (A :: B :: xs)) (h : e.valid) : (orHead e).valid := by
  intro v
  exact (orHead_holds e v).mpr (h v)

/-- Existential introduction preserves validity and the exact input witness. -/
theorem existsHead_valid {A : Semiproposition L 1} {xs : List (Proposition L)}
    (hA : ExistentialOnly L A) (t : SyntacticTerm L)
    (e : ContextExpansion L (instantiate A t :: xs)) (h : e.valid) :
    (existsHead hA t e).valid := by
  intro v
  exact (existsHead_holds hA t e v).mpr (h v)

end PRA243.Herbrand.ContextExpansion
