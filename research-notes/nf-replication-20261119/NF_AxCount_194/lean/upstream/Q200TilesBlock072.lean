module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile72 : checkTileInterval 1152 16 = true := by decide +kernel
theorem checkedTile73 : checkTileInterval 1168 16 = true := by decide +kernel

end P200.Source
