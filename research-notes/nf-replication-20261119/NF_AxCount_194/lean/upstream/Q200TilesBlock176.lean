module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile176 : checkTileInterval 2816 16 = true := by decide +kernel
theorem checkedTile177 : checkTileInterval 2832 16 = true := by decide +kernel

end P200.Source
