module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile130 : checkTileInterval 2080 16 = true := by decide +kernel
theorem checkedTile131 : checkTileInterval 2096 16 = true := by decide +kernel

end P200.Source
