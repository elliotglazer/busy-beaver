module
public import Q200TilesBlock036
public import Q200TilesBlock038
public import Q200TilesBlock040
public import Q200TilesBlock042
public import Q200TilesBlock044
public import Q200TilesBlock046
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_36 (i : Nat) (lo : 576 ≤ i) (hi : i < 768) : siteGeometry i = true := by
  by_cases h42 : i < 672
  · by_cases h39 : i < 624
    · by_cases h37 : i < 592
      · exact tile_on_interval checkedTile36 (by omega) (by omega)
      · by_cases h38 : i < 608
        · exact tile_on_interval checkedTile37 (by omega) (by omega)
        · exact tile_on_interval checkedTile38 (by omega) (by omega)
    · by_cases h40 : i < 640
      · exact tile_on_interval checkedTile39 (by omega) (by omega)
      · by_cases h41 : i < 656
        · exact tile_on_interval checkedTile40 (by omega) (by omega)
        · exact tile_on_interval checkedTile41 (by omega) (by omega)
  · by_cases h45 : i < 720
    · by_cases h43 : i < 688
      · exact tile_on_interval checkedTile42 (by omega) (by omega)
      · by_cases h44 : i < 704
        · exact tile_on_interval checkedTile43 (by omega) (by omega)
        · exact tile_on_interval checkedTile44 (by omega) (by omega)
    · by_cases h46 : i < 736
      · exact tile_on_interval checkedTile45 (by omega) (by omega)
      · by_cases h47 : i < 752
        · exact tile_on_interval checkedTile46 (by omega) (by omega)
        · exact tile_on_interval checkedTile47 (by omega) (by omega)
end P200.Source
