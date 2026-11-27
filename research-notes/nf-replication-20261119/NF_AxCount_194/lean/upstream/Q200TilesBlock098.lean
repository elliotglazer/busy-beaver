module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile98 : checkTileInterval 1568 16 = true := by decide +kernel
theorem checkedTile99 : checkTileInterval 1584 16 = true := by decide +kernel

end P200.Source
