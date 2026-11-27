module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile14 : checkTileInterval 224 16 = true := by decide +kernel
theorem checkedTile15 : checkTileInterval 240 16 = true := by decide +kernel

end P200.Source
