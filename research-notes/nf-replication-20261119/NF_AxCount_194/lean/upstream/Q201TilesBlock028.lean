module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile28 : checkTileInterval 448 16 = true := by decide +kernel
theorem checkedTile29 : checkTileInterval 464 16 = true := by decide +kernel

end P201.Source
