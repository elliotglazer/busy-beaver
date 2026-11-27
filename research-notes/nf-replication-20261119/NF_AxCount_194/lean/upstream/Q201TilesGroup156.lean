module
public import Q201TilesBlock156
public import Q201TilesBlock158
public import Q201TilesBlock160
public import Q201TilesBlock162
public import Q201TilesBlock164
public import Q201TilesBlock166
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_156 (i : Nat) (lo : 2496 ≤ i) (hi : i < 2688) : siteGeometry i = true := by
  by_cases h162 : i < 2592
  · by_cases h159 : i < 2544
    · by_cases h157 : i < 2512
      · exact tile_on_interval checkedTile156 (by omega) (by omega)
      · by_cases h158 : i < 2528
        · exact tile_on_interval checkedTile157 (by omega) (by omega)
        · exact tile_on_interval checkedTile158 (by omega) (by omega)
    · by_cases h160 : i < 2560
      · exact tile_on_interval checkedTile159 (by omega) (by omega)
      · by_cases h161 : i < 2576
        · exact tile_on_interval checkedTile160 (by omega) (by omega)
        · exact tile_on_interval checkedTile161 (by omega) (by omega)
  · by_cases h165 : i < 2640
    · by_cases h163 : i < 2608
      · exact tile_on_interval checkedTile162 (by omega) (by omega)
      · by_cases h164 : i < 2624
        · exact tile_on_interval checkedTile163 (by omega) (by omega)
        · exact tile_on_interval checkedTile164 (by omega) (by omega)
    · by_cases h166 : i < 2656
      · exact tile_on_interval checkedTile165 (by omega) (by omega)
      · by_cases h167 : i < 2672
        · exact tile_on_interval checkedTile166 (by omega) (by omega)
        · exact tile_on_interval checkedTile167 (by omega) (by omega)
end P201.Source
