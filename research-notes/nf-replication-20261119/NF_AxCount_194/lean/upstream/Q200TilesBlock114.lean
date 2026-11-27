module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile114 : checkTileInterval 1824 16 = true := by decide +kernel
theorem checkedTile115 : checkTileInterval 1840 16 = true := by decide +kernel

end P200.Source
