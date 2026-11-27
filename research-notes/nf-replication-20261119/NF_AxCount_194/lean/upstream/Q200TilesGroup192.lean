module
public import Q200TilesBlock192
public import Q200TilesBlock194
public import Q200TilesBlock196
public import Q200TilesBlock198
public import Q200TilesBlock200
public import Q200TilesBlock202
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_192 (i : Nat) (lo : 3072 ≤ i) (hi : i < 3264) : siteGeometry i = true := by
  by_cases h198 : i < 3168
  · by_cases h195 : i < 3120
    · by_cases h193 : i < 3088
      · exact tile_on_interval checkedTile192 (by omega) (by omega)
      · by_cases h194 : i < 3104
        · exact tile_on_interval checkedTile193 (by omega) (by omega)
        · exact tile_on_interval checkedTile194 (by omega) (by omega)
    · by_cases h196 : i < 3136
      · exact tile_on_interval checkedTile195 (by omega) (by omega)
      · by_cases h197 : i < 3152
        · exact tile_on_interval checkedTile196 (by omega) (by omega)
        · exact tile_on_interval checkedTile197 (by omega) (by omega)
  · by_cases h201 : i < 3216
    · by_cases h199 : i < 3184
      · exact tile_on_interval checkedTile198 (by omega) (by omega)
      · by_cases h200 : i < 3200
        · exact tile_on_interval checkedTile199 (by omega) (by omega)
        · exact tile_on_interval checkedTile200 (by omega) (by omega)
    · by_cases h202 : i < 3232
      · exact tile_on_interval checkedTile201 (by omega) (by omega)
      · by_cases h203 : i < 3248
        · exact tile_on_interval checkedTile202 (by omega) (by omega)
        · exact tile_on_interval checkedTile203 (by omega) (by omega)
end P200.Source
