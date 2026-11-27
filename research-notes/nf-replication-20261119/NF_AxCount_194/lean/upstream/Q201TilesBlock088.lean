module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile88 : checkTileInterval 1408 16 = true := by decide +kernel
theorem checkedTile89 : checkTileInterval 1424 16 = true := by decide +kernel

end P201.Source
