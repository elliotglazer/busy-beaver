module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile74 : checkTileInterval 1184 16 = true := by decide +kernel
theorem checkedTile75 : checkTileInterval 1200 16 = true := by decide +kernel

end P201.Source
