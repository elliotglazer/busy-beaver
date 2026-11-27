module
public import P200MachineSource
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source

def siteGeometry (i : Nat) : Bool :=
  let s := siteAt i
  s.address > 0 && s.depth == Nat.log2 s.address && s.depth ≤ 44 &&
    (i+1 == siteCount || highKey s == lowKey (siteAt (i+1)))
def checkTileInterval (lo length : Nat) : Bool := (List.range length).all fun j => siteGeometry (lo+j)
theorem tile_on_interval {lo length i : Nat} (h : checkTileInterval lo length = true)
    (h₁ : lo ≤ i) (h₂ : i < lo+length) : siteGeometry i = true := by
  have hv := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le h₁] using hv

end P200.Source
