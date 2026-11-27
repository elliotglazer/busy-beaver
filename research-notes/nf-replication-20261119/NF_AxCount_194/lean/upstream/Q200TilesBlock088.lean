module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile88 : checkTileInterval 1408 16 = true := by decide +kernel
theorem checkedTile89 : checkTileInterval 1424 16 = true := by decide +kernel

end P200.Source
