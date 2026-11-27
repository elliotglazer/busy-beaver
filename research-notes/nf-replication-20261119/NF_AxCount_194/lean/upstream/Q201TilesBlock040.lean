module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile40 : checkTileInterval 640 16 = true := by decide +kernel
theorem checkedTile41 : checkTileInterval 656 16 = true := by decide +kernel

end P201.Source
