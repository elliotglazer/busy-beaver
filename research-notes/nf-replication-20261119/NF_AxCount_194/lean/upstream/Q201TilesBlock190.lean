module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile190 : checkTileInterval 3040 16 = true := by decide +kernel
theorem checkedTile191 : checkTileInterval 3056 16 = true := by decide +kernel

end P201.Source
