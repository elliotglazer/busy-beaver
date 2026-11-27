module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile172 : checkTileInterval 2752 16 = true := by decide +kernel
theorem checkedTile173 : checkTileInterval 2768 16 = true := by decide +kernel

end P201.Source
