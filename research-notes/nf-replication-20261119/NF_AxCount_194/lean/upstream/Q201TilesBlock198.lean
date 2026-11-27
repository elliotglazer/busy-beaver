module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile198 : checkTileInterval 3168 16 = true := by decide +kernel
theorem checkedTile199 : checkTileInterval 3184 16 = true := by decide +kernel

end P201.Source
