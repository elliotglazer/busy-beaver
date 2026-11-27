module
public import P201MachineSource
public meta import P201MachineSource

public import Q201Odd
public import Q201Tiles
@[expose] public section

namespace P201.Source
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leavesTile : Bool :=
  lowKey (siteAt 0) == 2^39 &&
  highKey (siteAt (siteCount-1)) == 2^40 &&
  (List.range siteCount).all fun i =>
    let s := siteAt i
    s.address > 0 && s.depth == Nat.log2 s.address && s.depth ≤ 39 &&
      (i+1 == siteCount || highKey s == lowKey (siteAt (i+1)))

theorem complete_ordered_prefix_code : leavesTile = true := tiles_global


theorem unique_conditional_halt :
    (List.range siteCount).filter (fun i =>
      let s := siteAt i
      s.op == Primitive.dec && s.address % 2 == 1) = [3356] := odd_global

#print axioms unique_conditional_halt
end P201.Source
