module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile30 : checkTileInterval 480 16 = true := by decide +kernel
theorem checkedTile31 : checkTileInterval 496 16 = true := by decide +kernel

end P200.Source
