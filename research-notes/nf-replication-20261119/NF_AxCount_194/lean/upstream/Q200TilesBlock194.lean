module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile194 : checkTileInterval 3104 16 = true := by decide +kernel
theorem checkedTile195 : checkTileInterval 3120 16 = true := by decide +kernel

end P200.Source
