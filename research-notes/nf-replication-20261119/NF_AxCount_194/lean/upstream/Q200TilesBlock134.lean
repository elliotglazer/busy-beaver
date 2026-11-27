module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile134 : checkTileInterval 2144 16 = true := by decide +kernel
theorem checkedTile135 : checkTileInterval 2160 16 = true := by decide +kernel

end P200.Source
