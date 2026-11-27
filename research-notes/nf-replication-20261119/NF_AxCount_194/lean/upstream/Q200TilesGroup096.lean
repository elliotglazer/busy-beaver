module
public import Q200TilesBlock096
public import Q200TilesBlock098
public import Q200TilesBlock100
public import Q200TilesBlock102
public import Q200TilesBlock104
public import Q200TilesBlock106
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_96 (i : Nat) (lo : 1536 ≤ i) (hi : i < 1728) : siteGeometry i = true := by
  by_cases h102 : i < 1632
  · by_cases h99 : i < 1584
    · by_cases h97 : i < 1552
      · exact tile_on_interval checkedTile96 (by omega) (by omega)
      · by_cases h98 : i < 1568
        · exact tile_on_interval checkedTile97 (by omega) (by omega)
        · exact tile_on_interval checkedTile98 (by omega) (by omega)
    · by_cases h100 : i < 1600
      · exact tile_on_interval checkedTile99 (by omega) (by omega)
      · by_cases h101 : i < 1616
        · exact tile_on_interval checkedTile100 (by omega) (by omega)
        · exact tile_on_interval checkedTile101 (by omega) (by omega)
  · by_cases h105 : i < 1680
    · by_cases h103 : i < 1648
      · exact tile_on_interval checkedTile102 (by omega) (by omega)
      · by_cases h104 : i < 1664
        · exact tile_on_interval checkedTile103 (by omega) (by omega)
        · exact tile_on_interval checkedTile104 (by omega) (by omega)
    · by_cases h106 : i < 1696
      · exact tile_on_interval checkedTile105 (by omega) (by omega)
      · by_cases h107 : i < 1712
        · exact tile_on_interval checkedTile106 (by omega) (by omega)
        · exact tile_on_interval checkedTile107 (by omega) (by omega)
end P200.Source
