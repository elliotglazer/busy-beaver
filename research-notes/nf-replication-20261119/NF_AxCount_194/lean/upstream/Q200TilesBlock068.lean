module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile68 : checkTileInterval 1088 16 = true := by decide +kernel
theorem checkedTile69 : checkTileInterval 1104 16 = true := by decide +kernel

end P200.Source
