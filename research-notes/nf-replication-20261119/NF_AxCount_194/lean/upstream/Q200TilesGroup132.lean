module
public import Q200TilesBlock132
public import Q200TilesBlock134
public import Q200TilesBlock136
public import Q200TilesBlock138
public import Q200TilesBlock140
public import Q200TilesBlock142
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_132 (i : Nat) (lo : 2112 ≤ i) (hi : i < 2304) : siteGeometry i = true := by
  by_cases h138 : i < 2208
  · by_cases h135 : i < 2160
    · by_cases h133 : i < 2128
      · exact tile_on_interval checkedTile132 (by omega) (by omega)
      · by_cases h134 : i < 2144
        · exact tile_on_interval checkedTile133 (by omega) (by omega)
        · exact tile_on_interval checkedTile134 (by omega) (by omega)
    · by_cases h136 : i < 2176
      · exact tile_on_interval checkedTile135 (by omega) (by omega)
      · by_cases h137 : i < 2192
        · exact tile_on_interval checkedTile136 (by omega) (by omega)
        · exact tile_on_interval checkedTile137 (by omega) (by omega)
  · by_cases h141 : i < 2256
    · by_cases h139 : i < 2224
      · exact tile_on_interval checkedTile138 (by omega) (by omega)
      · by_cases h140 : i < 2240
        · exact tile_on_interval checkedTile139 (by omega) (by omega)
        · exact tile_on_interval checkedTile140 (by omega) (by omega)
    · by_cases h142 : i < 2272
      · exact tile_on_interval checkedTile141 (by omega) (by omega)
      · by_cases h143 : i < 2288
        · exact tile_on_interval checkedTile142 (by omega) (by omega)
        · exact tile_on_interval checkedTile143 (by omega) (by omega)
end P200.Source
