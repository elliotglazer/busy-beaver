module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile196 : checkTileInterval 3136 16 = true := by decide +kernel
theorem checkedTile197 : checkTileInterval 3152 16 = true := by decide +kernel

end P200.Source
