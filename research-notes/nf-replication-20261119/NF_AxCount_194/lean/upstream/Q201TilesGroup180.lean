module
public import Q201TilesBlock180
public import Q201TilesBlock182
public import Q201TilesBlock184
public import Q201TilesBlock186
public import Q201TilesBlock188
public import Q201TilesBlock190
@[expose] public section
set_option maxHeartbeats 0
namespace P201.Source
theorem tileGroup_180 (i : Nat) (lo : 2880 ≤ i) (hi : i < 3072) : siteGeometry i = true := by
  by_cases h186 : i < 2976
  · by_cases h183 : i < 2928
    · by_cases h181 : i < 2896
      · exact tile_on_interval checkedTile180 (by omega) (by omega)
      · by_cases h182 : i < 2912
        · exact tile_on_interval checkedTile181 (by omega) (by omega)
        · exact tile_on_interval checkedTile182 (by omega) (by omega)
    · by_cases h184 : i < 2944
      · exact tile_on_interval checkedTile183 (by omega) (by omega)
      · by_cases h185 : i < 2960
        · exact tile_on_interval checkedTile184 (by omega) (by omega)
        · exact tile_on_interval checkedTile185 (by omega) (by omega)
  · by_cases h189 : i < 3024
    · by_cases h187 : i < 2992
      · exact tile_on_interval checkedTile186 (by omega) (by omega)
      · by_cases h188 : i < 3008
        · exact tile_on_interval checkedTile187 (by omega) (by omega)
        · exact tile_on_interval checkedTile188 (by omega) (by omega)
    · by_cases h190 : i < 3040
      · exact tile_on_interval checkedTile189 (by omega) (by omega)
      · by_cases h191 : i < 3056
        · exact tile_on_interval checkedTile190 (by omega) (by omega)
        · exact tile_on_interval checkedTile191 (by omega) (by omega)
end P201.Source
