module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile156 : checkTileInterval 2496 16 = true := by decide +kernel
theorem checkedTile157 : checkTileInterval 2512 16 = true := by decide +kernel

end P201.Source
