module
public import Q201TilesBlock072
public import Q201TilesBlock074
public import Q201TilesBlock076
public import Q201TilesBlock078
public import Q201TilesBlock080
public import Q201TilesBlock082
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_72 (i : Nat) (lo : 1152 ≤ i) (hi : i < 1344) : siteGeometry i = true := by
  by_cases h78 : i < 1248
  · by_cases h75 : i < 1200
    · by_cases h73 : i < 1168
      · exact tile_on_interval checkedTile72 (by omega) (by omega)
      · by_cases h74 : i < 1184
        · exact tile_on_interval checkedTile73 (by omega) (by omega)
        · exact tile_on_interval checkedTile74 (by omega) (by omega)
    · by_cases h76 : i < 1216
      · exact tile_on_interval checkedTile75 (by omega) (by omega)
      · by_cases h77 : i < 1232
        · exact tile_on_interval checkedTile76 (by omega) (by omega)
        · exact tile_on_interval checkedTile77 (by omega) (by omega)
  · by_cases h81 : i < 1296
    · by_cases h79 : i < 1264
      · exact tile_on_interval checkedTile78 (by omega) (by omega)
      · by_cases h80 : i < 1280
        · exact tile_on_interval checkedTile79 (by omega) (by omega)
        · exact tile_on_interval checkedTile80 (by omega) (by omega)
    · by_cases h82 : i < 1312
      · exact tile_on_interval checkedTile81 (by omega) (by omega)
      · by_cases h83 : i < 1328
        · exact tile_on_interval checkedTile82 (by omega) (by omega)
        · exact tile_on_interval checkedTile83 (by omega) (by omega)
end P201.Source
