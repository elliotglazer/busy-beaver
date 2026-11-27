module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile206 : checkTileInterval 3296 16 = true := by decide +kernel
theorem checkedTile207 : checkTileInterval 3312 16 = true := by decide +kernel

end P200.Source
