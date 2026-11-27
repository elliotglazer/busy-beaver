module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile64 : checkTileInterval 1024 16 = true := by decide +kernel
theorem checkedTile65 : checkTileInterval 1040 16 = true := by decide +kernel

end P200.Source
