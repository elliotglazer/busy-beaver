module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile164 : checkTileInterval 2624 16 = true := by decide +kernel
theorem checkedTile165 : checkTileInterval 2640 16 = true := by decide +kernel

end P201.Source
