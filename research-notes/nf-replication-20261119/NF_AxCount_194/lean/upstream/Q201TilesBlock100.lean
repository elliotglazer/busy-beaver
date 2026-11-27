module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile100 : checkTileInterval 1600 16 = true := by decide +kernel
theorem checkedTile101 : checkTileInterval 1616 16 = true := by decide +kernel

end P201.Source
