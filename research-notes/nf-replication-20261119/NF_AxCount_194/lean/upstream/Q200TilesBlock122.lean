module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile122 : checkTileInterval 1952 16 = true := by decide +kernel
theorem checkedTile123 : checkTileInterval 1968 16 = true := by decide +kernel

end P200.Source
