module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile132 : checkTileInterval 2112 16 = true := by decide +kernel
theorem checkedTile133 : checkTileInterval 2128 16 = true := by decide +kernel

end P200.Source
