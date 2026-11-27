module
public import Q200TilesBlock144
public import Q200TilesBlock146
public import Q200TilesBlock148
public import Q200TilesBlock150
public import Q200TilesBlock152
public import Q200TilesBlock154
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_144 (i : Nat) (lo : 2304 ≤ i) (hi : i < 2496) : siteGeometry i = true := by
  by_cases h150 : i < 2400
  · by_cases h147 : i < 2352
    · by_cases h145 : i < 2320
      · exact tile_on_interval checkedTile144 (by omega) (by omega)
      · by_cases h146 : i < 2336
        · exact tile_on_interval checkedTile145 (by omega) (by omega)
        · exact tile_on_interval checkedTile146 (by omega) (by omega)
    · by_cases h148 : i < 2368
      · exact tile_on_interval checkedTile147 (by omega) (by omega)
      · by_cases h149 : i < 2384
        · exact tile_on_interval checkedTile148 (by omega) (by omega)
        · exact tile_on_interval checkedTile149 (by omega) (by omega)
  · by_cases h153 : i < 2448
    · by_cases h151 : i < 2416
      · exact tile_on_interval checkedTile150 (by omega) (by omega)
      · by_cases h152 : i < 2432
        · exact tile_on_interval checkedTile151 (by omega) (by omega)
        · exact tile_on_interval checkedTile152 (by omega) (by omega)
    · by_cases h154 : i < 2464
      · exact tile_on_interval checkedTile153 (by omega) (by omega)
      · by_cases h155 : i < 2480
        · exact tile_on_interval checkedTile154 (by omega) (by omega)
        · exact tile_on_interval checkedTile155 (by omega) (by omega)
end P200.Source
