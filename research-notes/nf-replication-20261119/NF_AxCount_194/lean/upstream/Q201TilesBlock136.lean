module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile136 : checkTileInterval 2176 16 = true := by decide +kernel
theorem checkedTile137 : checkTileInterval 2192 16 = true := by decide +kernel

end P201.Source
