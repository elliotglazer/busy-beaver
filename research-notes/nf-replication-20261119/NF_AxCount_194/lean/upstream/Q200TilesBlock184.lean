module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile184 : checkTileInterval 2944 16 = true := by decide +kernel
theorem checkedTile185 : checkTileInterval 2960 16 = true := by decide +kernel

end P200.Source
