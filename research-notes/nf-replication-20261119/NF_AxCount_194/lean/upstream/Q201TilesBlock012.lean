module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile12 : checkTileInterval 192 16 = true := by decide +kernel
theorem checkedTile13 : checkTileInterval 208 16 = true := by decide +kernel

end P201.Source
