module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile166 : checkTileInterval 2656 16 = true := by decide +kernel
theorem checkedTile167 : checkTileInterval 2672 16 = true := by decide +kernel

end P201.Source
