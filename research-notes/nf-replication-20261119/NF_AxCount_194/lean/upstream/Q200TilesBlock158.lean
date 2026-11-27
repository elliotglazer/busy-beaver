module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile158 : checkTileInterval 2528 16 = true := by decide +kernel
theorem checkedTile159 : checkTileInterval 2544 16 = true := by decide +kernel

end P200.Source
