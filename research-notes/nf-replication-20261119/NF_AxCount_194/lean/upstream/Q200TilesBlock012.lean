module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile12 : checkTileInterval 192 16 = true := by decide +kernel
theorem checkedTile13 : checkTileInterval 208 16 = true := by decide +kernel

end P200.Source
