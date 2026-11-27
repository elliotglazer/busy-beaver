module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile202 : checkTileInterval 3232 16 = true := by decide +kernel
theorem checkedTile203 : checkTileInterval 3248 16 = true := by decide +kernel

end P200.Source
