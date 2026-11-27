module
public import Q200TilesBlock168
public import Q200TilesBlock170
public import Q200TilesBlock172
public import Q200TilesBlock174
public import Q200TilesBlock176
public import Q200TilesBlock178
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_168 (i : Nat) (lo : 2688 ≤ i) (hi : i < 2880) : siteGeometry i = true := by
  by_cases h174 : i < 2784
  · by_cases h171 : i < 2736
    · by_cases h169 : i < 2704
      · exact tile_on_interval checkedTile168 (by omega) (by omega)
      · by_cases h170 : i < 2720
        · exact tile_on_interval checkedTile169 (by omega) (by omega)
        · exact tile_on_interval checkedTile170 (by omega) (by omega)
    · by_cases h172 : i < 2752
      · exact tile_on_interval checkedTile171 (by omega) (by omega)
      · by_cases h173 : i < 2768
        · exact tile_on_interval checkedTile172 (by omega) (by omega)
        · exact tile_on_interval checkedTile173 (by omega) (by omega)
  · by_cases h177 : i < 2832
    · by_cases h175 : i < 2800
      · exact tile_on_interval checkedTile174 (by omega) (by omega)
      · by_cases h176 : i < 2816
        · exact tile_on_interval checkedTile175 (by omega) (by omega)
        · exact tile_on_interval checkedTile176 (by omega) (by omega)
    · by_cases h178 : i < 2848
      · exact tile_on_interval checkedTile177 (by omega) (by omega)
      · by_cases h179 : i < 2864
        · exact tile_on_interval checkedTile178 (by omega) (by omega)
        · exact tile_on_interval checkedTile179 (by omega) (by omega)
end P200.Source
