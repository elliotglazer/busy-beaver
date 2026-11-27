module
public import Q200TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem checkedTile200 : checkTileInterval 3200 16 = true := by decide +kernel
theorem checkedTile201 : checkTileInterval 3216 16 = true := by decide +kernel

end P200.Source
