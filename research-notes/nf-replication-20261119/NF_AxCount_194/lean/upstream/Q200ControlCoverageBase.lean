module
public import P200CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control

def eligibleControl (lo len : Nat) : List Nat := (List.range' lo len).filter (fun i => isControl (Source.siteAt i))
theorem eligibleControl_append (lo a b : Nat) : eligibleControl lo a ++ eligibleControl (lo+a) b = eligibleControl lo (a+b) := by
  unfold eligibleControl
  rw [←List.filter_append]
  congr 1
  simpa only [Nat.one_mul] using (List.range'_append (s:=lo) (m:=a) (n:=b) (step:=1))

end P200.Control
