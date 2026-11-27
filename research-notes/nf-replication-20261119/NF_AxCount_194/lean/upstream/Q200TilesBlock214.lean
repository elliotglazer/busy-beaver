module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile214 : checkTileInterval 3424 16 = true := by decide +kernel
theorem checkedTile215 : checkTileInterval 3440 6 = true := by decide +kernel

end P200.Source
