module
public import C200Rows
public import NumericalLogic

@[expose] public section
namespace C198

open NF192.Numerical NF192.Emitter
open SetTheory.BusyBeaver.ZFC

private def numericalLanguage : DominatedImplication.Language Nat where
  imp := imp
  below := Nat.le
  refl := Nat.le_refl
  grow_left := fun y h => Nat.le_trans h (imp_ge_left _ y)
  grow_right := fun x h => Nat.le_trans h (imp_ge_right x _)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The final congruence row at counter zero follows from the retained rows. -/
theorem missing_row2 (prov : Nat → Prop)
    (mp : ∀ {x y}, prov (imp x y) → prov x → prov y)
    (front : ∀ a b c u x, u ≤ a → x ∈ (C200.rowList a b c u).take 9 → prov x)
    (positive : ∀ a b c, 0 < c → prov (row2 a b c))
    (a b : Nat) : prov (row2 a b 0) := by
  have h : DominatedImplication.Restricted numericalLanguage prov := {
    mp := mp
    rho8 := fun x y z u hu => front x y z u (row0 x y z u) hu (by simp [C200.rowList])
  }
  have k (p q : Nat) : prov (imp p (imp q p)) := DominatedImplication.k h p q
  have trans {p q r : Nat} (pq : prov (imp p q)) (qr : prov (imp q r)) : prov (imp p r) :=
    mp (mp (DominatedImplication.composition h p q r) pq) qr
  have euclid (x y z : Nat) : prov (imp (eqn x y) (imp (eqn x z) (eqn z y))) :=
    front x y z 0 (row6 x y z) (Nat.zero_le _) (by simp [C200.rowList])
  have refl (x : Nat) : prov (eqn x x) := by
    have constant : prov (eqn (app (konst x) 0) x) :=
      front 0 x 0 0 (row4 0 x) (Nat.zero_le _) (by simp [C200.rowList])
    exact mp (mp (euclid (app (konst x) 0) x x) constant) constant
  have sym (x y : Nat) : prov (imp (eqn x y) (eqn y x)) :=
    mp (euclid x x y) (refl x)
  cases b with
  | zero => exact mp (k (eqn (app a 0) (app a 0)) (eqn 0 0)) (refl (app a 0))
  | succ b =>
    exact trans (sym 0 (b+1))
      (trans (positive a 0 (b+1) (Nat.zero_lt_succ _)) (sym (app a (b+1)) (app a 0)))

end C198
#print axioms C198.missing_row2
