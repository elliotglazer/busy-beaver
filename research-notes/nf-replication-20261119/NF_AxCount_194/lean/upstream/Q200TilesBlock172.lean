module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile172 : checkTileInterval 2752 16 = true := by decide +kernel
theorem checkedTile173 : checkTileInterval 2768 16 = true := by decide +kernel

end P200.Source
