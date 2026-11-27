module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile212 : checkTileInterval 3392 16 = true := by decide +kernel
theorem checkedTile213 : checkTileInterval 3408 16 = true := by decide +kernel

end P201.Source
