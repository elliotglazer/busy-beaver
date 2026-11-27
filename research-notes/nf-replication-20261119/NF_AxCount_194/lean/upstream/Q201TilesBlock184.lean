module
public import Q201TilesBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem checkedTile184 : checkTileInterval 2944 16 = true := by decide +kernel
theorem checkedTile185 : checkTileInterval 2960 16 = true := by decide +kernel

end P201.Source
