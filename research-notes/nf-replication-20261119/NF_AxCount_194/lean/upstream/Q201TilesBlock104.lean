module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile104 : checkTileInterval 1664 16 = true := by decide +kernel
theorem checkedTile105 : checkTileInterval 1680 16 = true := by decide +kernel

end P201.Source
