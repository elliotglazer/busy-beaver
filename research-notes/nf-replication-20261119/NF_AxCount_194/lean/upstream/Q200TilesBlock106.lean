module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile106 : checkTileInterval 1696 16 = true := by decide +kernel
theorem checkedTile107 : checkTileInterval 1712 16 = true := by decide +kernel

end P200.Source
