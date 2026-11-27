module
public import Q200TilesBlock204
public import Q200TilesBlock206
public import Q200TilesBlock208
public import Q200TilesBlock210
public import Q200TilesBlock212
public import Q200TilesBlock214
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_204 (i : Nat) (lo : 3264 ≤ i) (hi : i < 3446) : siteGeometry i = true := by
  by_cases h210 : i < 3360
  · by_cases h207 : i < 3312
    · by_cases h205 : i < 3280
      · exact tile_on_interval checkedTile204 (by omega) (by omega)
      · by_cases h206 : i < 3296
        · exact tile_on_interval checkedTile205 (by omega) (by omega)
        · exact tile_on_interval checkedTile206 (by omega) (by omega)
    · by_cases h208 : i < 3328
      · exact tile_on_interval checkedTile207 (by omega) (by omega)
      · by_cases h209 : i < 3344
        · exact tile_on_interval checkedTile208 (by omega) (by omega)
        · exact tile_on_interval checkedTile209 (by omega) (by omega)
  · by_cases h213 : i < 3408
    · by_cases h211 : i < 3376
      · exact tile_on_interval checkedTile210 (by omega) (by omega)
      · by_cases h212 : i < 3392
        · exact tile_on_interval checkedTile211 (by omega) (by omega)
        · exact tile_on_interval checkedTile212 (by omega) (by omega)
    · by_cases h214 : i < 3424
      · exact tile_on_interval checkedTile213 (by omega) (by omega)
      · by_cases h215 : i < 3440
        · exact tile_on_interval checkedTile214 (by omega) (by omega)
        · exact tile_on_interval checkedTile215 (by omega) (by omega)
end P200.Source
