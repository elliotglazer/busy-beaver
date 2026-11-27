module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile128 : checkTileInterval 2048 16 = true := by decide +kernel
theorem checkedTile129 : checkTileInterval 2064 16 = true := by decide +kernel

end P200.Source
