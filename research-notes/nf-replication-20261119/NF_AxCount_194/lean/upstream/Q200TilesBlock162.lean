module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile162 : checkTileInterval 2592 16 = true := by decide +kernel
theorem checkedTile163 : checkTileInterval 2608 16 = true := by decide +kernel

end P200.Source
