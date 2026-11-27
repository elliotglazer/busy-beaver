module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile86 : checkTileInterval 1376 16 = true := by decide +kernel
theorem checkedTile87 : checkTileInterval 1392 16 = true := by decide +kernel

end P201.Source
