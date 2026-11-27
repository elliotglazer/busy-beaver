module

public import Champion.PRA243.Proof.FiniteExpansion

/-!
Ordered contexts of finite expansions, with pointwise merge and the validity
step needed for the conjunction rule in the Herbrand extraction.

The list index records the exact source formula at every occurrence. This
module does not identify differently ordered lists or supply the later
adapter from Foundation's multiset sequents.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

/-- One typed expansion for every occurrence of an ordered formula context. -/
inductive ContextExpansion (L : Language) : List (Proposition L) → Type _
  | nil : ContextExpansion L []
  | cons {A : Proposition L} {context : List (Proposition L)}
      (head : Expansion L A) (tail : ContextExpansion L context) :
      ContextExpansion L (A :: context)

namespace ContextExpansion

/-- A context reads as the disjunction of its finite expansion readings. -/
def holds (v : AtomValuation L) {context : List (Proposition L)}
    (e : ContextExpansion L context) : Prop :=
  match e with
  | .nil => False
  | .cons head tail => head.holds v ∨ tail.holds v

/-- Truth at every Boolean valuation of the unchanged source-language atoms. -/
def valid {context : List (Proposition L)} (e : ContextExpansion L context) : Prop :=
  ∀ v : AtomValuation L, e.holds v

/-- Merge only corresponding occurrences of the exact same indexed context. -/
def merge {context : List (Proposition L)}
    (left right : ContextExpansion L context) : ContextExpansion L context :=
  match left, right with
  | .nil, .nil => .nil
  | .cons a tail, .cons b other => .cons (Expansion.merge a b) (merge tail other)
termination_by structural left

/-- Either context reading implies the reading of its pointwise merge. -/
theorem merge_dominates {context : List (Proposition L)}
    (left right : ContextExpansion L context) (v : AtomValuation L) :
    (left.holds v ∨ right.holds v) → (merge left right).holds v := by
  induction left with
  | nil =>
      cases right
      exact fun h => h.elim id id
  | cons a tail ih =>
      cases right with
      | cons b other =>
          change ((a.holds v ∨ tail.holds v) ∨ (b.holds v ∨ other.holds v)) →
            ((Expansion.merge a b).holds v ∨ (merge tail other).holds v)
          intro h
          rcases h with (h | h) | (h | h)
          · exact Or.inl (Expansion.merge_dominates a b v (Or.inl h))
          · exact Or.inr (ih other (Or.inl h))
          · exact Or.inl (Expansion.merge_dominates a b v (Or.inr h))
          · exact Or.inr (ih other (Or.inr h))

/--
The conjunction step at one valuation. Both old context expansions contribute
to the merged context, so witnesses from either premise remain available.
-/
theorem and_rule {context : List (Proposition L)} {A B : Proposition L}
    (left right : ContextExpansion L context) (a : Expansion L A) (b : Expansion L B)
    (v : AtomValuation L)
    (hleft : (ContextExpansion.cons a left).holds v)
    (hright : (ContextExpansion.cons b right).holds v) :
    (ContextExpansion.cons (Expansion.and a b) (merge left right)).holds v := by
  change a.holds v ∨ left.holds v at hleft
  change b.holds v ∨ right.holds v at hright
  change (a.holds v ∧ b.holds v) ∨ (merge left right).holds v
  rcases hleft with ha | hl
  · rcases hright with hb | hr
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (merge_dominates left right v (Or.inr hr))
  · exact Or.inr (merge_dominates left right v (Or.inl hl))

/-- Lift the pointwise conjunction step to validity of both premise contexts. -/
theorem and_valid {context : List (Proposition L)} {A B : Proposition L}
    (left right : ContextExpansion L context) (a : Expansion L A) (b : Expansion L B)
    (hleft : (ContextExpansion.cons a left).valid)
    (hright : (ContextExpansion.cons b right).valid) :
    (ContextExpansion.cons (Expansion.and a b) (merge left right)).valid := by
  intro v
  exact and_rule left right a b v (hleft v) (hright v)

end ContextExpansion
end PRA243.Herbrand
