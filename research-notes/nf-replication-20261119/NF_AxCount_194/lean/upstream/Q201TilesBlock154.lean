module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile154 : checkTileInterval 2464 16 = true := by decide +kernel
theorem checkedTile155 : checkTileInterval 2480 16 = true := by decide +kernel

end P201.Source
