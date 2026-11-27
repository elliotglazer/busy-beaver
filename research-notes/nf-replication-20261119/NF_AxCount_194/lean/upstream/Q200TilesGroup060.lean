module
public import Q200TilesBlock060
public import Q200TilesBlock062
public import Q200TilesBlock064
public import Q200TilesBlock066
public import Q200TilesBlock068
public import Q200TilesBlock070
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_60 (i : Nat) (lo : 960 ≤ i) (hi : i < 1152) : siteGeometry i = true := by
  by_cases h66 : i < 1056
  · by_cases h63 : i < 1008
    · by_cases h61 : i < 976
      · exact tile_on_interval checkedTile60 (by omega) (by omega)
      · by_cases h62 : i < 992
        · exact tile_on_interval checkedTile61 (by omega) (by omega)
        · exact tile_on_interval checkedTile62 (by omega) (by omega)
    · by_cases h64 : i < 1024
      · exact tile_on_interval checkedTile63 (by omega) (by omega)
      · by_cases h65 : i < 1040
        · exact tile_on_interval checkedTile64 (by omega) (by omega)
        · exact tile_on_interval checkedTile65 (by omega) (by omega)
  · by_cases h69 : i < 1104
    · by_cases h67 : i < 1072
      · exact tile_on_interval checkedTile66 (by omega) (by omega)
      · by_cases h68 : i < 1088
        · exact tile_on_interval checkedTile67 (by omega) (by omega)
        · exact tile_on_interval checkedTile68 (by omega) (by omega)
    · by_cases h70 : i < 1120
      · exact tile_on_interval checkedTile69 (by omega) (by omega)
      · by_cases h71 : i < 1136
        · exact tile_on_interval checkedTile70 (by omega) (by omega)
        · exact tile_on_interval checkedTile71 (by omega) (by omega)
end P200.Source
