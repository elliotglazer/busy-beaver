module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile90 : checkTileInterval 1440 16 = true := by decide +kernel
theorem checkedTile91 : checkTileInterval 1456 16 = true := by decide +kernel

end P200.Source
