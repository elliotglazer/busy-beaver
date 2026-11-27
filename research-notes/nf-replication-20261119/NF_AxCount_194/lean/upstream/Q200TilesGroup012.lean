module
public import Q200TilesBlock012
public import Q200TilesBlock014
public import Q200TilesBlock016
public import Q200TilesBlock018
public import Q200TilesBlock020
public import Q200TilesBlock022
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_12 (i : Nat) (lo : 192 ≤ i) (hi : i < 384) : siteGeometry i = true := by
  by_cases h18 : i < 288
  · by_cases h15 : i < 240
    · by_cases h13 : i < 208
      · exact tile_on_interval checkedTile12 (by omega) (by omega)
      · by_cases h14 : i < 224
        · exact tile_on_interval checkedTile13 (by omega) (by omega)
        · exact tile_on_interval checkedTile14 (by omega) (by omega)
    · by_cases h16 : i < 256
      · exact tile_on_interval checkedTile15 (by omega) (by omega)
      · by_cases h17 : i < 272
        · exact tile_on_interval checkedTile16 (by omega) (by omega)
        · exact tile_on_interval checkedTile17 (by omega) (by omega)
  · by_cases h21 : i < 336
    · by_cases h19 : i < 304
      · exact tile_on_interval checkedTile18 (by omega) (by omega)
      · by_cases h20 : i < 320
        · exact tile_on_interval checkedTile19 (by omega) (by omega)
        · exact tile_on_interval checkedTile20 (by omega) (by omega)
    · by_cases h22 : i < 352
      · exact tile_on_interval checkedTile21 (by omega) (by omega)
      · by_cases h23 : i < 368
        · exact tile_on_interval checkedTile22 (by omega) (by omega)
        · exact tile_on_interval checkedTile23 (by omega) (by omega)
end P200.Source
