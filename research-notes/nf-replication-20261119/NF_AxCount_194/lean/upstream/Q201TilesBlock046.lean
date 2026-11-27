module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile46 : checkTileInterval 736 16 = true := by decide +kernel
theorem checkedTile47 : checkTileInterval 752 16 = true := by decide +kernel

end P201.Source
