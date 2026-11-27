module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile92 : checkTileInterval 1472 16 = true := by decide +kernel
theorem checkedTile93 : checkTileInterval 1488 16 = true := by decide +kernel

end P201.Source
