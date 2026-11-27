module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile74 : checkTileInterval 1184 16 = true := by decide +kernel
theorem checkedTile75 : checkTileInterval 1200 16 = true := by decide +kernel

end P200.Source
