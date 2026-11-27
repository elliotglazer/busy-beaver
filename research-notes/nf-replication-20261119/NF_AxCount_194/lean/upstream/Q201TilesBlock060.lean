module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile60 : checkTileInterval 960 16 = true := by decide +kernel
theorem checkedTile61 : checkTileInterval 976 16 = true := by decide +kernel

end P201.Source
