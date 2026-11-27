module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile78 : checkTileInterval 1248 16 = true := by decide +kernel
theorem checkedTile79 : checkTileInterval 1264 16 = true := by decide +kernel

end P200.Source
