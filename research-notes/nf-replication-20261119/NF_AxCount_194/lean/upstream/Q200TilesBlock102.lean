module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile102 : checkTileInterval 1632 16 = true := by decide +kernel
theorem checkedTile103 : checkTileInterval 1648 16 = true := by decide +kernel

end P200.Source
