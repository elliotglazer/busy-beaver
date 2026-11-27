module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile82 : checkTileInterval 1312 16 = true := by decide +kernel
theorem checkedTile83 : checkTileInterval 1328 16 = true := by decide +kernel

end P200.Source
