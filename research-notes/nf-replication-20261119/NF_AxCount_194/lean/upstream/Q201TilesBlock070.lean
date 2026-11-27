module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile70 : checkTileInterval 1120 16 = true := by decide +kernel
theorem checkedTile71 : checkTileInterval 1136 16 = true := by decide +kernel

end P201.Source
