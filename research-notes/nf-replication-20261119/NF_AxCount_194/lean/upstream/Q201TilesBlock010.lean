module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile10 : checkTileInterval 160 16 = true := by decide +kernel
theorem checkedTile11 : checkTileInterval 176 16 = true := by decide +kernel

end P201.Source
