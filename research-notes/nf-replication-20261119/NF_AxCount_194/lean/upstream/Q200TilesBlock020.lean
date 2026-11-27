module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile20 : checkTileInterval 320 16 = true := by decide +kernel
theorem checkedTile21 : checkTileInterval 336 16 = true := by decide +kernel

end P200.Source
