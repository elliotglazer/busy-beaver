module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile182 : checkTileInterval 2912 16 = true := by decide +kernel
theorem checkedTile183 : checkTileInterval 2928 16 = true := by decide +kernel

end P200.Source
