module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile110 : checkTileInterval 1760 16 = true := by decide +kernel
theorem checkedTile111 : checkTileInterval 1776 16 = true := by decide +kernel

end P201.Source
