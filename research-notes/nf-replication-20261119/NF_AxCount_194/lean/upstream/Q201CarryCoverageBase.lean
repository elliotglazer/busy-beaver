module
public import P201CarryWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry

def eligibleCarry (lo len : Nat) : List Nat := (List.range' lo len).filter (fun k => selected (k/2) (k%2 == 1))
theorem eligibleCarry_append (lo a b : Nat) : eligibleCarry lo a ++ eligibleCarry (lo+a) b = eligibleCarry lo (a+b) := by
  unfold eligibleCarry
  rw [←List.filter_append]
  congr 1
  simpa only [Nat.one_mul] using (List.range'_append (s:=lo) (m:=a) (n:=b) (step:=1))

end P201.Carry
