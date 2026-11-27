module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile120 : checkTileInterval 1920 16 = true := by decide +kernel
theorem checkedTile121 : checkTileInterval 1936 16 = true := by decide +kernel

end P200.Source
