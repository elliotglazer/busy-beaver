module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile32 : checkTileInterval 512 16 = true := by decide +kernel
theorem checkedTile33 : checkTileInterval 528 16 = true := by decide +kernel

end P201.Source
