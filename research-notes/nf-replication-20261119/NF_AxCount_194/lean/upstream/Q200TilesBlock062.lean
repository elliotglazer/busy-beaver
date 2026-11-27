module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile62 : checkTileInterval 992 16 = true := by decide +kernel
theorem checkedTile63 : checkTileInterval 1008 16 = true := by decide +kernel

end P200.Source
