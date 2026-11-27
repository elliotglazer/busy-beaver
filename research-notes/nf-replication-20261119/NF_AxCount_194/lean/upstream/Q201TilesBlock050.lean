module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile50 : checkTileInterval 800 16 = true := by decide +kernel
theorem checkedTile51 : checkTileInterval 816 16 = true := by decide +kernel

end P201.Source
