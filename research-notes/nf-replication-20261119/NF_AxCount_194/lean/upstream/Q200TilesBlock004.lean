module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile4 : checkTileInterval 64 16 = true := by decide +kernel
theorem checkedTile5 : checkTileInterval 80 16 = true := by decide +kernel

end P200.Source
