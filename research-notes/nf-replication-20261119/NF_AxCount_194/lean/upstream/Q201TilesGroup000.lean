module
public import Q201TilesBlock000
public import Q201TilesBlock002
public import Q201TilesBlock004
public import Q201TilesBlock006
public import Q201TilesBlock008
public import Q201TilesBlock010
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_0 (i : Nat) (lo : 0 ≤ i) (hi : i < 192) : siteGeometry i = true := by
  by_cases h6 : i < 96
  · by_cases h3 : i < 48
    · by_cases h1 : i < 16
      · exact tile_on_interval checkedTile0 (by omega) (by omega)
      · by_cases h2 : i < 32
        · exact tile_on_interval checkedTile1 (by omega) (by omega)
        · exact tile_on_interval checkedTile2 (by omega) (by omega)
    · by_cases h4 : i < 64
      · exact tile_on_interval checkedTile3 (by omega) (by omega)
      · by_cases h5 : i < 80
        · exact tile_on_interval checkedTile4 (by omega) (by omega)
        · exact tile_on_interval checkedTile5 (by omega) (by omega)
  · by_cases h9 : i < 144
    · by_cases h7 : i < 112
      · exact tile_on_interval checkedTile6 (by omega) (by omega)
      · by_cases h8 : i < 128
        · exact tile_on_interval checkedTile7 (by omega) (by omega)
        · exact tile_on_interval checkedTile8 (by omega) (by omega)
    · by_cases h10 : i < 160
      · exact tile_on_interval checkedTile9 (by omega) (by omega)
      · by_cases h11 : i < 176
        · exact tile_on_interval checkedTile10 (by omega) (by omega)
        · exact tile_on_interval checkedTile11 (by omega) (by omega)
end P201.Source
