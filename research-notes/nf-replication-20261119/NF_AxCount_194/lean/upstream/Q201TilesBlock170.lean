module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile170 : checkTileInterval 2720 16 = true := by decide +kernel
theorem checkedTile171 : checkTileInterval 2736 16 = true := by decide +kernel

end P201.Source
