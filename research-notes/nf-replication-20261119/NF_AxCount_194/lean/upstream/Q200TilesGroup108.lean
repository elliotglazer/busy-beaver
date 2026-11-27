module
public import Q200TilesBlock108
public import Q200TilesBlock110
public import Q200TilesBlock112
public import Q200TilesBlock114
public import Q200TilesBlock116
public import Q200TilesBlock118
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_108 (i : Nat) (lo : 1728 ≤ i) (hi : i < 1920) : siteGeometry i = true := by
  by_cases h114 : i < 1824
  · by_cases h111 : i < 1776
    · by_cases h109 : i < 1744
      · exact tile_on_interval checkedTile108 (by omega) (by omega)
      · by_cases h110 : i < 1760
        · exact tile_on_interval checkedTile109 (by omega) (by omega)
        · exact tile_on_interval checkedTile110 (by omega) (by omega)
    · by_cases h112 : i < 1792
      · exact tile_on_interval checkedTile111 (by omega) (by omega)
      · by_cases h113 : i < 1808
        · exact tile_on_interval checkedTile112 (by omega) (by omega)
        · exact tile_on_interval checkedTile113 (by omega) (by omega)
  · by_cases h117 : i < 1872
    · by_cases h115 : i < 1840
      · exact tile_on_interval checkedTile114 (by omega) (by omega)
      · by_cases h116 : i < 1856
        · exact tile_on_interval checkedTile115 (by omega) (by omega)
        · exact tile_on_interval checkedTile116 (by omega) (by omega)
    · by_cases h118 : i < 1888
      · exact tile_on_interval checkedTile117 (by omega) (by omega)
      · by_cases h119 : i < 1904
        · exact tile_on_interval checkedTile118 (by omega) (by omega)
        · exact tile_on_interval checkedTile119 (by omega) (by omega)
end P200.Source
