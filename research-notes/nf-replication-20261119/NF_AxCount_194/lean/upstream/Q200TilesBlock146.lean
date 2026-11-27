module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile146 : checkTileInterval 2336 16 = true := by decide +kernel
theorem checkedTile147 : checkTileInterval 2352 16 = true := by decide +kernel

end P200.Source
