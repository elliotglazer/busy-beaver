module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile124 : checkTileInterval 1984 16 = true := by decide +kernel
theorem checkedTile125 : checkTileInterval 2000 16 = true := by decide +kernel

end P201.Source
