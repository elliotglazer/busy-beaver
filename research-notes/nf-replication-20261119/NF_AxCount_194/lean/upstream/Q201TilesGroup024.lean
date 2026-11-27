module
public import Q201TilesBlock024
public import Q201TilesBlock026
public import Q201TilesBlock028
public import Q201TilesBlock030
public import Q201TilesBlock032
public import Q201TilesBlock034
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_24 (i : Nat) (lo : 384 ≤ i) (hi : i < 576) : siteGeometry i = true := by
  by_cases h30 : i < 480
  · by_cases h27 : i < 432
    · by_cases h25 : i < 400
      · exact tile_on_interval checkedTile24 (by omega) (by omega)
      · by_cases h26 : i < 416
        · exact tile_on_interval checkedTile25 (by omega) (by omega)
        · exact tile_on_interval checkedTile26 (by omega) (by omega)
    · by_cases h28 : i < 448
      · exact tile_on_interval checkedTile27 (by omega) (by omega)
      · by_cases h29 : i < 464
        · exact tile_on_interval checkedTile28 (by omega) (by omega)
        · exact tile_on_interval checkedTile29 (by omega) (by omega)
  · by_cases h33 : i < 528
    · by_cases h31 : i < 496
      · exact tile_on_interval checkedTile30 (by omega) (by omega)
      · by_cases h32 : i < 512
        · exact tile_on_interval checkedTile31 (by omega) (by omega)
        · exact tile_on_interval checkedTile32 (by omega) (by omega)
    · by_cases h34 : i < 544
      · exact tile_on_interval checkedTile33 (by omega) (by omega)
      · by_cases h35 : i < 560
        · exact tile_on_interval checkedTile34 (by omega) (by omega)
        · exact tile_on_interval checkedTile35 (by omega) (by omega)
end P201.Source
