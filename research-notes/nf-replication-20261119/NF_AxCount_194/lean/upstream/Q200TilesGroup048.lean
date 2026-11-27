module
public import Q200TilesBlock048
public import Q200TilesBlock050
public import Q200TilesBlock052
public import Q200TilesBlock054
public import Q200TilesBlock056
public import Q200TilesBlock058
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
theorem tileGroup_48 (i : Nat) (lo : 768 ≤ i) (hi : i < 960) : siteGeometry i = true := by
  by_cases h54 : i < 864
  · by_cases h51 : i < 816
    · by_cases h49 : i < 784
      · exact tile_on_interval checkedTile48 (by omega) (by omega)
      · by_cases h50 : i < 800
        · exact tile_on_interval checkedTile49 (by omega) (by omega)
        · exact tile_on_interval checkedTile50 (by omega) (by omega)
    · by_cases h52 : i < 832
      · exact tile_on_interval checkedTile51 (by omega) (by omega)
      · by_cases h53 : i < 848
        · exact tile_on_interval checkedTile52 (by omega) (by omega)
        · exact tile_on_interval checkedTile53 (by omega) (by omega)
  · by_cases h57 : i < 912
    · by_cases h55 : i < 880
      · exact tile_on_interval checkedTile54 (by omega) (by omega)
      · by_cases h56 : i < 896
        · exact tile_on_interval checkedTile55 (by omega) (by omega)
        · exact tile_on_interval checkedTile56 (by omega) (by omega)
    · by_cases h58 : i < 928
      · exact tile_on_interval checkedTile57 (by omega) (by omega)
      · by_cases h59 : i < 944
        · exact tile_on_interval checkedTile58 (by omega) (by omega)
        · exact tile_on_interval checkedTile59 (by omega) (by omega)
end P200.Source
