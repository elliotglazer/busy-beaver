module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile108 : checkTileInterval 1728 16 = true := by decide +kernel
theorem checkedTile109 : checkTileInterval 1744 16 = true := by decide +kernel

end P200.Source
