module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile168 : checkTileInterval 2688 16 = true := by decide +kernel
theorem checkedTile169 : checkTileInterval 2704 16 = true := by decide +kernel

end P200.Source
