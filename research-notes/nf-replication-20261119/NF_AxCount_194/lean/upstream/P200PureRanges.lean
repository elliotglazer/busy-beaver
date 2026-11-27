module
public import P200ArithmeticReturnFinite
public import P200CarryFinite
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
namespace P200PureRanges
def Between (P : Nat → Prop) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → P i

theorem join {P : Nat → Prop} {lo mid hi : Nat}
    (a : Between P lo mid) (b : Between P mid hi) : Between P lo hi := by
  intro i lower upper
  by_cases h : i < mid
  · exact a i lower h
  · exact b i (Nat.le_of_not_gt h) upper

theorem cons {f : α → Bool} {x : α} {xs : List α}
    (h : f x = true) (hs : xs.all f = true) : (x::xs).all f = true := by
  simp [h, hs]
theorem append {f : α → Bool} {xs ys : List α}
    (h : xs.all f = true) (hs : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [List.all_append, h, hs]
end P200PureRanges

namespace P200.FiniteCarry.Pure

def checkRange (lo size : Nat) : Bool := (List.range size).all fun j => check (lo+j)
theorem checked_in_range {lo size i : Nat} (checked : checkRange lo size = true)
    (lower : lo ≤ i) (upper : i < lo+size) : check i = true := by
  have h := List.all_eq_true.mp checked (i-lo) (List.mem_range.mpr (by omega))
  simpa only [show lo+(i-lo) = i by omega] using h
end P200.FiniteCarry.Pure
