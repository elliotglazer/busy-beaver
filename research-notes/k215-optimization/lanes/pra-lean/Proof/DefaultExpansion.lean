module

public import Champion.PRA243.Proof.ContextExpansion

/-!
Default finite expansions and the weakening step of the cut-free extraction.
An existential default has an empty witness list. Conjunction and disjunction
retain their exact source shape. The fragment evidence excludes universal
quantifiers; no interpretation or consistency premise is used.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

variable {L : Language}

namespace ExistentialOnly

/-- Extract the left conjunct's fragment evidence without eliminating into data. -/
theorem and_left {n : Nat} {A B : Semiproposition L n}
    (h : ExistentialOnly L (.and A B)) : ExistentialOnly L A := by
  cases h with
  | and hA hB => exact hA

/-- Extract the right conjunct's fragment evidence. -/
theorem and_right {n : Nat} {A B : Semiproposition L n}
    (h : ExistentialOnly L (.and A B)) : ExistentialOnly L B := by
  cases h with
  | and hA hB => exact hB

/-- Extract the left disjunct's fragment evidence. -/
theorem or_left {n : Nat} {A B : Semiproposition L n}
    (h : ExistentialOnly L (.or A B)) : ExistentialOnly L A := by
  cases h with
  | or hA hB => exact hA

/-- Extract the right disjunct's fragment evidence. -/
theorem or_right {n : Nat} {A B : Semiproposition L n}
    (h : ExistentialOnly L (.or A B)) : ExistentialOnly L B := by
  cases h with
  | or hA hB => exact hB

/-- An existential formula retains fragment evidence for its bound-variable body. -/
theorem exs_body {n : Nat} {A : Semiproposition L (n + 1)}
    (h : ExistentialOnly L (.exs A)) : ExistentialOnly L A := by
  cases h with
  | exs hA => exact hA

/-- A universal formula cannot belong to the existential fragment. -/
theorem all_false {n : Nat} {A : Semiproposition L (n + 1)}
    (h : ExistentialOnly L (.all A)) : False := by
  cases h

end ExistentialOnly

namespace Expansion

/--
Construct a finite expansion by recursion on the source formula, not by
eliminating its Prop-valued fragment evidence into Type. Existential witness
lists are empty; atoms and propositional connectives keep their source shape.
-/
def defaultExpansion (A : Proposition L) : ExistentialOnly L A → Expansion L A :=
  match A with
  | .verum => fun _ => .verum
  | .falsum => fun _ => .falsum
  | .rel r ts => fun _ => .rel r ts
  | .nrel r ts => fun _ => .nrel r ts
  | .and A B => fun h =>
      .and (defaultExpansion A h.and_left) (defaultExpansion B h.and_right)
  | .or A B => fun h =>
      .or (defaultExpansion A h.or_left) (defaultExpansion B h.or_right)
  | .all _ => fun h => False.elim h.all_false
  | .exs _ => fun h => .exsNil h.exs_body
termination_by A.complexity
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    | exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

/-- The empty existential default reads as falsity, independently of its body. -/
theorem default_exs_reading {A : Semiproposition L 1} (h : ExistentialOnly L (.exs A)) :
    (defaultExpansion (.exs A) h).reading = QfFormula.falsum := by
  simp only [defaultExpansion, reading]

end Expansion

namespace ContextExpansion

/-- Add the exact requested formula occurrence with its canonical default expansion. -/
def weaken {context : List (Proposition L)} (e : ContextExpansion L context)
    (A : Proposition L) (h : ExistentialOnly L A) : ContextExpansion L (A :: context) :=
  .cons (Expansion.defaultExpansion A h) e

/-- The old disjunction remains true after adding a default expansion. -/
theorem holds_weaken {context : List (Proposition L)} (e : ContextExpansion L context)
    (A : Proposition L) (h : ExistentialOnly L A) (v : AtomValuation L)
    (he : e.holds v) : (weaken e A h).holds v :=
  Or.inr he

/-- Weakening preserves validity at every original atomic valuation. -/
theorem valid_weaken {context : List (Proposition L)} (e : ContextExpansion L context)
    (A : Proposition L) (h : ExistentialOnly L A) (he : e.valid) :
    (weaken e A h).valid := by
  intro v
  exact holds_weaken e A h v (he v)

end ContextExpansion
end PRA243.Herbrand
