module
public import Q200TilesEnds
public import Q200TilesGroup000
public import Q200TilesGroup012
public import Q200TilesGroup024
public import Q200TilesGroup036
public import Q200TilesGroup048
public import Q200TilesGroup060
public import Q200TilesGroup072
public import Q200TilesGroup084
public import Q200TilesGroup096
public import Q200TilesGroup108
public import Q200TilesGroup120
public import Q200TilesGroup132
public import Q200TilesGroup144
public import Q200TilesGroup156
public import Q200TilesGroup168
public import Q200TilesGroup180
public import Q200TilesGroup192
public import Q200TilesGroup204
@[expose] public section
set_option maxHeartbeats 0
namespace P200.Source
set_option maxRecDepth 200000
theorem all_tile_geometry (i : Nat) (h : i < 3446) : siteGeometry i = true := by
  by_cases h9 : i < 1728
  · by_cases h4 : i < 768
    · by_cases h2 : i < 384
      · by_cases h1 : i < 192
        · exact tileGroup_0 i (by omega) (by omega)
        · exact tileGroup_12 i (by omega) (by omega)
      · by_cases h3 : i < 576
        · exact tileGroup_24 i (by omega) (by omega)
        · exact tileGroup_36 i (by omega) (by omega)
    · by_cases h6 : i < 1152
      · by_cases h5 : i < 960
        · exact tileGroup_48 i (by omega) (by omega)
        · exact tileGroup_60 i (by omega) (by omega)
      · by_cases h7 : i < 1344
        · exact tileGroup_72 i (by omega) (by omega)
        · by_cases h8 : i < 1536
          · exact tileGroup_84 i (by omega) (by omega)
          · exact tileGroup_96 i (by omega) (by omega)
  · by_cases h13 : i < 2496
    · by_cases h11 : i < 2112
      · by_cases h10 : i < 1920
        · exact tileGroup_108 i (by omega) (by omega)
        · exact tileGroup_120 i (by omega) (by omega)
      · by_cases h12 : i < 2304
        · exact tileGroup_132 i (by omega) (by omega)
        · exact tileGroup_144 i (by omega) (by omega)
    · by_cases h15 : i < 2880
      · by_cases h14 : i < 2688
        · exact tileGroup_156 i (by omega) (by omega)
        · exact tileGroup_168 i (by omega) (by omega)
      · by_cases h16 : i < 3072
        · exact tileGroup_180 i (by omega) (by omega)
        · by_cases h17 : i < 3264
          · exact tileGroup_192 i (by omega) (by omega)
          · exact tileGroup_204 i (by omega) (by omega)
private theorem geometry_all :
    (List.range siteCount).all siteGeometry = true :=
  (List.all_eq_true (l:=List.range siteCount) (p:=siteGeometry)).mpr
    (fun i h => all_tile_geometry i (List.mem_range.mp h))
theorem tiles_global :
    (lowKey (siteAt 0) == 2^44 && highKey (siteAt (siteCount-1)) == 2^45 && (List.range siteCount).all siteGeometry) = true :=
  (Bool.and_eq_true_iff (x:=((lowKey (siteAt 0) == 2^44) && (highKey (siteAt (siteCount-1)) == 2^45)))
      (y:=(List.range siteCount).all siteGeometry)).mpr ⟨
    (Bool.and_eq_true_iff (x:=(lowKey (siteAt 0) == 2^44)) (y:=(highKey (siteAt (siteCount-1)) == 2^45))).mpr
      ⟨low_endpoint,high_endpoint⟩,geometry_all⟩
#print axioms tiles_global
end P200.Source
