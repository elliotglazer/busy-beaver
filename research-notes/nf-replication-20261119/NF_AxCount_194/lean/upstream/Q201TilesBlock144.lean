module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile144 : checkTileInterval 2304 16 = true := by decide +kernel
theorem checkedTile145 : checkTileInterval 2320 16 = true := by decide +kernel

end P201.Source
