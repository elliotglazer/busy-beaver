module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile188 : checkTileInterval 3008 16 = true := by decide +kernel
theorem checkedTile189 : checkTileInterval 3024 16 = true := by decide +kernel

end P201.Source
