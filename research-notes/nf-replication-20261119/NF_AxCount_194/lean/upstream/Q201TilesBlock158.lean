module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile158 : checkTileInterval 2528 16 = true := by decide +kernel
theorem checkedTile159 : checkTileInterval 2544 16 = true := by decide +kernel

end P201.Source
