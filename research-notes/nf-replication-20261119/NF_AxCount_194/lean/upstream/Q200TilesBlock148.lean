module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile148 : checkTileInterval 2368 16 = true := by decide +kernel
theorem checkedTile149 : checkTileInterval 2384 16 = true := by decide +kernel

end P200.Source
