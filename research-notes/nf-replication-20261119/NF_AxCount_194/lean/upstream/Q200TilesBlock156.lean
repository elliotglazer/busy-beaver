module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile156 : checkTileInterval 2496 16 = true := by decide +kernel
theorem checkedTile157 : checkTileInterval 2512 16 = true := by decide +kernel

end P200.Source
