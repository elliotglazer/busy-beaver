module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile154 : checkTileInterval 2464 16 = true := by decide +kernel
theorem checkedTile155 : checkTileInterval 2480 16 = true := by decide +kernel

end P200.Source
