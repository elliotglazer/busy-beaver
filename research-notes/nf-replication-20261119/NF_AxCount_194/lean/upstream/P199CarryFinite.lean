module
public import P199PureFiniteCarryAll
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry
theorem all_finite_carries (pc : Nat) (hi : pc < 3446) (zero : Bool)
    (active : selected (Source.siteAt pc) zero = true) : Valid pc zero := by
  let key := 2 * pc + zero.toNat
  have more : key < 6892 := by cases zero <;> simp [key] <;> omega
  have hit := Pure.all_rows key (by omega) more
  have p : key / 2 = pc := by cases zero <;> simp [key] <;> omega
  have z : (key % 2 == 1) = zero := by cases zero <;> simp [key]
  apply of_decide_eq_true
  simpa only [check,p,z,active,ite_true] using hit

#print axioms all_finite_carries
end P199.FiniteCarry
