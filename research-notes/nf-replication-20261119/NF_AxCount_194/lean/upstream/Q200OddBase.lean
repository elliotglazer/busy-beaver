module
public import P200MachineSource
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source

def oddSiteP (i : Nat) : Bool := let s := siteAt i; s.op == Primitive.dec && s.address % 2 == 1
def checkOddInterval (lo length : Nat) : Bool :=
  (List.range length).all fun j => oddSiteP (lo + j) == (lo + j == 3356)
theorem odd_on_interval {lo length i : Nat} (h : checkOddInterval lo length = true)
    (h₁ : lo ≤ i) (h₂ : i < lo+length) : oddSiteP i = (i == 3356) := by
  have hv := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le h₁, beq_iff_eq] using hv

end P200.Source
