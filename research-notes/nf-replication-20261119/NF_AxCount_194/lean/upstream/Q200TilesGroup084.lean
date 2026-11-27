module
public import Q200TilesBlock084
public import Q200TilesBlock086
public import Q200TilesBlock088
public import Q200TilesBlock090
public import Q200TilesBlock092
public import Q200TilesBlock094
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_84 (i : Nat) (lo : 1344 ≤ i) (hi : i < 1536) : siteGeometry i = true := by
  by_cases h90 : i < 1440
  · by_cases h87 : i < 1392
    · by_cases h85 : i < 1360
      · exact tile_on_interval checkedTile84 (by omega) (by omega)
      · by_cases h86 : i < 1376
        · exact tile_on_interval checkedTile85 (by omega) (by omega)
        · exact tile_on_interval checkedTile86 (by omega) (by omega)
    · by_cases h88 : i < 1408
      · exact tile_on_interval checkedTile87 (by omega) (by omega)
      · by_cases h89 : i < 1424
        · exact tile_on_interval checkedTile88 (by omega) (by omega)
        · exact tile_on_interval checkedTile89 (by omega) (by omega)
  · by_cases h93 : i < 1488
    · by_cases h91 : i < 1456
      · exact tile_on_interval checkedTile90 (by omega) (by omega)
      · by_cases h92 : i < 1472
        · exact tile_on_interval checkedTile91 (by omega) (by omega)
        · exact tile_on_interval checkedTile92 (by omega) (by omega)
    · by_cases h94 : i < 1504
      · exact tile_on_interval checkedTile93 (by omega) (by omega)
      · by_cases h95 : i < 1520
        · exact tile_on_interval checkedTile94 (by omega) (by omega)
        · exact tile_on_interval checkedTile95 (by omega) (by omega)
end P200.Source
