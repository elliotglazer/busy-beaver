module

public import Champion.PRA243.Proof.ClosedGrounding

/-!
The exact outer-quantifier view of Foundation's inner-first existential
iteration and closure. All bound-arity transports are explicit. The final
operation transports an actual grounded expansion to its outer existential
constructor without changing its reading or witnesses.
-/

@[expose] public section

namespace PRA243.Herbrand

open FFL.FirstOrder

/-- Transport in an indexed family; this does not rewrite variable values. -/
def indexCast {alpha : Nat → Type*} {n m : Nat} (h : n = m) (a : alpha n) :
    alpha m := h ▸ a

theorem indexCast_trans {alpha : Nat → Type*} {n m k : Nat}
    (h : n = m) (g : m = k) (a : alpha n) :
    indexCast g (indexCast h a) = indexCast (h.trans g) a := by
  cases h
  cases g
  rfl

/-- Type transport commutes with the actual existential constructor. -/
theorem indexCast_exs {alpha : Nat → Type*} [ExsQuantifier alpha]
    {n m : Nat} (h : n = m) (a : alpha (n + 1)) :
    indexCast h (ExsQuantifier.exs a) =
      ExsQuantifier.exs (indexCast (congrArg (fun k => k + 1) h) a) := by
  cases h
  rfl

/-- The domain arity for the inner-first and outer-first views is the same. -/
theorem outer_index_eq (n k : Nat) : n + (k + 1) = (n + 1) + k :=
  Nat.add_right_comm n k 1

/-- Expose the outer binder of the exact existing inner-first iteration. -/
theorem exsItr_outer {alpha : Nat → Type*} [ExsQuantifier alpha] (k : Nat) :
    ∀ {n : Nat} (a : alpha (n + (k + 1))),
      exsItr (n := n) (k + 1) a =
        ExsQuantifier.exs
          (exsItr (n := n + 1) k (indexCast (outer_index_eq n k) a)) := by
  induction k with
  | zero =>
      intro n a
      rfl
  | succ k ih =>
      intro n a
      change exsItr (n := n) (k + 1) (ExsQuantifier.exs a) =
        ExsQuantifier.exs
          (exsItr (n := n + 1) (k + 1)
            (indexCast (outer_index_eq n (k + 1)) a))
      rw [ih (ExsQuantifier.exs a), indexCast_exs]
      rfl

/-- Closure is iteration at zero, with its required input-arity transport. -/
theorem exsClosure_eq_itr {alpha : Nat → Type*} [ExsQuantifier alpha] (k : Nat) :
    ∀ a : alpha k,
      exsClosure a = exsItr (n := 0) k (indexCast (Nat.zero_add k).symm a) := by
  induction k with
  | zero =>
      intro a
      rfl
  | succ k ih =>
      intro a
      change exsClosure (ExsQuantifier.exs a) =
        exsItr (n := 0) (k + 1) (indexCast (Nat.zero_add (k + 1)).symm a)
      rw [ih (ExsQuantifier.exs a), indexCast_exs]
      rfl

variable {L : Language}

/-- The actual one-bound-variable body underneath existential closure. -/
def outerBody {xi : Type*} {k : Nat} (A : Semiformula L xi (k + 1)) :
    Semiformula L xi 1 :=
  exsItr (n := 1) k (indexCast (Nat.add_comm k 1) A)

/-- Literal formula equality, with no permutation of the original bound slots. -/
theorem exsClosure_eq_outer {xi : Type*} {k : Nat}
    (A : Semiformula L xi (k + 1)) :
    exsClosure A = Semiformula.exs (outerBody A) := by
  rw [exsClosure_eq_itr (k + 1) A, exsItr_outer k]
  unfold outerBody
  rw [indexCast_trans]
  rfl

namespace Expansion

/-- Expose the outer constructor of an actual closure expansion. -/
def outerClosure {k : Nat} {A : Semiproposition L (k + 1)}
    (e : Expansion L (exsClosure A)) :
    Expansion L (Semiformula.exs (outerBody A)) :=
  cast (exsClosure_eq_outer A) e

/-- The outer view retains the identical finite reading and all its branches. -/
theorem outerClosure_reading {k : Nat} {A : Semiproposition L (k + 1)}
    (e : Expansion L (exsClosure A)) :
    (outerClosure e).reading = e.reading :=
  cast_reading (exsClosure_eq_outer A) e

/-- The outer view retains groundness of every original stored witness and atom. -/
theorem outerClosure_ground {k : Nat} {A : Semiproposition L (k + 1)}
    (e : Expansion L (exsClosure A)) :
    Ground (outerClosure e) ↔ Ground e :=
  ground_cast (exsClosure_eq_outer A) e

end Expansion
end PRA243.Herbrand
