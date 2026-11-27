module
public import Q201TilesBlock120
public import Q201TilesBlock122
public import Q201TilesBlock124
public import Q201TilesBlock126
public import Q201TilesBlock128
public import Q201TilesBlock130
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_120 (i : Nat) (lo : 1920 ≤ i) (hi : i < 2112) : siteGeometry i = true := by
  by_cases h126 : i < 2016
  · by_cases h123 : i < 1968
    · by_cases h121 : i < 1936
      · exact tile_on_interval checkedTile120 (by omega) (by omega)
      · by_cases h122 : i < 1952
        · exact tile_on_interval checkedTile121 (by omega) (by omega)
        · exact tile_on_interval checkedTile122 (by omega) (by omega)
    · by_cases h124 : i < 1984
      · exact tile_on_interval checkedTile123 (by omega) (by omega)
      · by_cases h125 : i < 2000
        · exact tile_on_interval checkedTile124 (by omega) (by omega)
        · exact tile_on_interval checkedTile125 (by omega) (by omega)
  · by_cases h129 : i < 2064
    · by_cases h127 : i < 2032
      · exact tile_on_interval checkedTile126 (by omega) (by omega)
      · by_cases h128 : i < 2048
        · exact tile_on_interval checkedTile127 (by omega) (by omega)
        · exact tile_on_interval checkedTile128 (by omega) (by omega)
    · by_cases h130 : i < 2080
      · exact tile_on_interval checkedTile129 (by omega) (by omega)
      · by_cases h131 : i < 2096
        · exact tile_on_interval checkedTile130 (by omega) (by omega)
        · exact tile_on_interval checkedTile131 (by omega) (by omega)
end P201.Source
