module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile80 : checkTileInterval 1280 16 = true := by decide +kernel
theorem checkedTile81 : checkTileInterval 1296 16 = true := by decide +kernel

end P201.Source
