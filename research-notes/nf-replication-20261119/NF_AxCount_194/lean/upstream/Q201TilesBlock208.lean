module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile208 : checkTileInterval 3328 16 = true := by decide +kernel
theorem checkedTile209 : checkTileInterval 3344 16 = true := by decide +kernel

end P201.Source
