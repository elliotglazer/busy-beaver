module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile204 : checkTileInterval 3264 16 = true := by decide +kernel
theorem checkedTile205 : checkTileInterval 3280 16 = true := by decide +kernel

end P201.Source
