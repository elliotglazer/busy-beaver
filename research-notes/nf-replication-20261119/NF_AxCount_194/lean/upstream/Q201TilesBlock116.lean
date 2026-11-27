module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile116 : checkTileInterval 1856 16 = true := by decide +kernel
theorem checkedTile117 : checkTileInterval 1872 16 = true := by decide +kernel

end P201.Source
