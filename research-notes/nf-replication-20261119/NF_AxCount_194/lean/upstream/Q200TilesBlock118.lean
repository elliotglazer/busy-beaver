module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile118 : checkTileInterval 1888 16 = true := by decide +kernel
theorem checkedTile119 : checkTileInterval 1904 16 = true := by decide +kernel

end P200.Source
