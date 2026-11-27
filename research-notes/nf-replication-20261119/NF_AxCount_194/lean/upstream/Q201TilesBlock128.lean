module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile128 : checkTileInterval 2048 16 = true := by decide +kernel
theorem checkedTile129 : checkTileInterval 2064 16 = true := by decide +kernel

end P201.Source
