module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile84 : checkTileInterval 1344 16 = true := by decide +kernel
theorem checkedTile85 : checkTileInterval 1360 16 = true := by decide +kernel

end P200.Source
