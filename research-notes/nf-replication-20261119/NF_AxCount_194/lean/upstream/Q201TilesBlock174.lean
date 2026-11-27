module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile174 : checkTileInterval 2784 16 = true := by decide +kernel
theorem checkedTile175 : checkTileInterval 2800 16 = true := by decide +kernel

end P201.Source
