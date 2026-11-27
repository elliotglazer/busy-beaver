module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile152 : checkTileInterval 2432 16 = true := by decide +kernel
theorem checkedTile153 : checkTileInterval 2448 16 = true := by decide +kernel

end P200.Source
