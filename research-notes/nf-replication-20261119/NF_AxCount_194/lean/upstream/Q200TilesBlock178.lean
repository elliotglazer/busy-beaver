module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile178 : checkTileInterval 2848 16 = true := by decide +kernel
theorem checkedTile179 : checkTileInterval 2864 16 = true := by decide +kernel

end P200.Source
