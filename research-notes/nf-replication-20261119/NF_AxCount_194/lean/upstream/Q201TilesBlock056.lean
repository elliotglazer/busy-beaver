module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile56 : checkTileInterval 896 16 = true := by decide +kernel
theorem checkedTile57 : checkTileInterval 912 16 = true := by decide +kernel

end P201.Source
