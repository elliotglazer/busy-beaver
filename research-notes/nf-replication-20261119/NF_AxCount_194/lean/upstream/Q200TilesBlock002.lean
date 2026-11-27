module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile2 : checkTileInterval 32 16 = true := by decide +kernel
theorem checkedTile3 : checkTileInterval 48 16 = true := by decide +kernel

end P200.Source
