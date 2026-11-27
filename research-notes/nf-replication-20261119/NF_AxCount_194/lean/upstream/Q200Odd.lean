module
public import Q200OddBlock000
public import Q200OddBlock002
public import Q200OddBlock004
public import Q200OddBlock006
public import Q200OddBlock008
public import Q200OddBlock010
public import Q200OddBlock012
public import Q200OddBlock014
public import Q200OddBlock016
public import Q200OddBlock018
public import Q200OddBlock020
public import Q200OddBlock022
public import Q200OddBlock024
public import Q200OddBlock026
public import Q200OddBlock028
public import Q200OddBlock030
public import Q200OddBlock032
public import Q200OddBlock034
public import Q200OddBlock036
public import Q200OddBlock038
public import Q200OddBlock040
public import Q200OddBlock042
public import Q200OddBlock044
public import Q200OddBlock046
public import Q200OddBlock048
public import Q200OddBlock050
public import Q200OddBlock052
public import Q200OddBlock054
public import Q200OddBlock056
public import Q200OddBlock058
public import Q200OddBlock060
public import Q200OddBlock062
public import Q200OddBlock064
public import Q200OddBlock066
public import Q200OddBlock068
public import Q200OddBlock070
public import Q200OddBlock072
public import Q200OddBlock074
public import Q200OddBlock076
public import Q200OddBlock078
public import Q200OddBlock080
public import Q200OddBlock082
public import Q200OddBlock084
public import Q200OddBlock086
public import Q200OddBlock088
public import Q200OddBlock090
public import Q200OddBlock092
public import Q200OddBlock094
public import Q200OddBlock096
public import Q200OddBlock098
public import Q200OddBlock100
public import Q200OddBlock102
public import Q200OddBlock104
public import Q200OddBlock106
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd_iff_last (i : Nat) (h : i < 3446) : oddSiteP i = (i == 3356) := by
  by_cases h54 : i < 1728
  · by_cases h27 : i < 864
    · by_cases h13 : i < 416
      · by_cases h6 : i < 192
        · by_cases h3 : i < 96
          · by_cases h1 : i < 32
            · exact odd_on_interval odd0 (by omega) (by omega)
            · by_cases h2 : i < 64
              · exact odd_on_interval odd1 (by omega) (by omega)
              · exact odd_on_interval odd2 (by omega) (by omega)
          · by_cases h4 : i < 128
            · exact odd_on_interval odd3 (by omega) (by omega)
            · by_cases h5 : i < 160
              · exact odd_on_interval odd4 (by omega) (by omega)
              · exact odd_on_interval odd5 (by omega) (by omega)
        · by_cases h9 : i < 288
          · by_cases h7 : i < 224
            · exact odd_on_interval odd6 (by omega) (by omega)
            · by_cases h8 : i < 256
              · exact odd_on_interval odd7 (by omega) (by omega)
              · exact odd_on_interval odd8 (by omega) (by omega)
          · by_cases h11 : i < 352
            · by_cases h10 : i < 320
              · exact odd_on_interval odd9 (by omega) (by omega)
              · exact odd_on_interval odd10 (by omega) (by omega)
            · by_cases h12 : i < 384
              · exact odd_on_interval odd11 (by omega) (by omega)
              · exact odd_on_interval odd12 (by omega) (by omega)
      · by_cases h20 : i < 640
        · by_cases h16 : i < 512
          · by_cases h14 : i < 448
            · exact odd_on_interval odd13 (by omega) (by omega)
            · by_cases h15 : i < 480
              · exact odd_on_interval odd14 (by omega) (by omega)
              · exact odd_on_interval odd15 (by omega) (by omega)
          · by_cases h18 : i < 576
            · by_cases h17 : i < 544
              · exact odd_on_interval odd16 (by omega) (by omega)
              · exact odd_on_interval odd17 (by omega) (by omega)
            · by_cases h19 : i < 608
              · exact odd_on_interval odd18 (by omega) (by omega)
              · exact odd_on_interval odd19 (by omega) (by omega)
        · by_cases h23 : i < 736
          · by_cases h21 : i < 672
            · exact odd_on_interval odd20 (by omega) (by omega)
            · by_cases h22 : i < 704
              · exact odd_on_interval odd21 (by omega) (by omega)
              · exact odd_on_interval odd22 (by omega) (by omega)
          · by_cases h25 : i < 800
            · by_cases h24 : i < 768
              · exact odd_on_interval odd23 (by omega) (by omega)
              · exact odd_on_interval odd24 (by omega) (by omega)
            · by_cases h26 : i < 832
              · exact odd_on_interval odd25 (by omega) (by omega)
              · exact odd_on_interval odd26 (by omega) (by omega)
    · by_cases h40 : i < 1280
      · by_cases h33 : i < 1056
        · by_cases h30 : i < 960
          · by_cases h28 : i < 896
            · exact odd_on_interval odd27 (by omega) (by omega)
            · by_cases h29 : i < 928
              · exact odd_on_interval odd28 (by omega) (by omega)
              · exact odd_on_interval odd29 (by omega) (by omega)
          · by_cases h31 : i < 992
            · exact odd_on_interval odd30 (by omega) (by omega)
            · by_cases h32 : i < 1024
              · exact odd_on_interval odd31 (by omega) (by omega)
              · exact odd_on_interval odd32 (by omega) (by omega)
        · by_cases h36 : i < 1152
          · by_cases h34 : i < 1088
            · exact odd_on_interval odd33 (by omega) (by omega)
            · by_cases h35 : i < 1120
              · exact odd_on_interval odd34 (by omega) (by omega)
              · exact odd_on_interval odd35 (by omega) (by omega)
          · by_cases h38 : i < 1216
            · by_cases h37 : i < 1184
              · exact odd_on_interval odd36 (by omega) (by omega)
              · exact odd_on_interval odd37 (by omega) (by omega)
            · by_cases h39 : i < 1248
              · exact odd_on_interval odd38 (by omega) (by omega)
              · exact odd_on_interval odd39 (by omega) (by omega)
      · by_cases h47 : i < 1504
        · by_cases h43 : i < 1376
          · by_cases h41 : i < 1312
            · exact odd_on_interval odd40 (by omega) (by omega)
            · by_cases h42 : i < 1344
              · exact odd_on_interval odd41 (by omega) (by omega)
              · exact odd_on_interval odd42 (by omega) (by omega)
          · by_cases h45 : i < 1440
            · by_cases h44 : i < 1408
              · exact odd_on_interval odd43 (by omega) (by omega)
              · exact odd_on_interval odd44 (by omega) (by omega)
            · by_cases h46 : i < 1472
              · exact odd_on_interval odd45 (by omega) (by omega)
              · exact odd_on_interval odd46 (by omega) (by omega)
        · by_cases h50 : i < 1600
          · by_cases h48 : i < 1536
            · exact odd_on_interval odd47 (by omega) (by omega)
            · by_cases h49 : i < 1568
              · exact odd_on_interval odd48 (by omega) (by omega)
              · exact odd_on_interval odd49 (by omega) (by omega)
          · by_cases h52 : i < 1664
            · by_cases h51 : i < 1632
              · exact odd_on_interval odd50 (by omega) (by omega)
              · exact odd_on_interval odd51 (by omega) (by omega)
            · by_cases h53 : i < 1696
              · exact odd_on_interval odd52 (by omega) (by omega)
              · exact odd_on_interval odd53 (by omega) (by omega)
  · by_cases h81 : i < 2592
    · by_cases h67 : i < 2144
      · by_cases h60 : i < 1920
        · by_cases h57 : i < 1824
          · by_cases h55 : i < 1760
            · exact odd_on_interval odd54 (by omega) (by omega)
            · by_cases h56 : i < 1792
              · exact odd_on_interval odd55 (by omega) (by omega)
              · exact odd_on_interval odd56 (by omega) (by omega)
          · by_cases h58 : i < 1856
            · exact odd_on_interval odd57 (by omega) (by omega)
            · by_cases h59 : i < 1888
              · exact odd_on_interval odd58 (by omega) (by omega)
              · exact odd_on_interval odd59 (by omega) (by omega)
        · by_cases h63 : i < 2016
          · by_cases h61 : i < 1952
            · exact odd_on_interval odd60 (by omega) (by omega)
            · by_cases h62 : i < 1984
              · exact odd_on_interval odd61 (by omega) (by omega)
              · exact odd_on_interval odd62 (by omega) (by omega)
          · by_cases h65 : i < 2080
            · by_cases h64 : i < 2048
              · exact odd_on_interval odd63 (by omega) (by omega)
              · exact odd_on_interval odd64 (by omega) (by omega)
            · by_cases h66 : i < 2112
              · exact odd_on_interval odd65 (by omega) (by omega)
              · exact odd_on_interval odd66 (by omega) (by omega)
      · by_cases h74 : i < 2368
        · by_cases h70 : i < 2240
          · by_cases h68 : i < 2176
            · exact odd_on_interval odd67 (by omega) (by omega)
            · by_cases h69 : i < 2208
              · exact odd_on_interval odd68 (by omega) (by omega)
              · exact odd_on_interval odd69 (by omega) (by omega)
          · by_cases h72 : i < 2304
            · by_cases h71 : i < 2272
              · exact odd_on_interval odd70 (by omega) (by omega)
              · exact odd_on_interval odd71 (by omega) (by omega)
            · by_cases h73 : i < 2336
              · exact odd_on_interval odd72 (by omega) (by omega)
              · exact odd_on_interval odd73 (by omega) (by omega)
        · by_cases h77 : i < 2464
          · by_cases h75 : i < 2400
            · exact odd_on_interval odd74 (by omega) (by omega)
            · by_cases h76 : i < 2432
              · exact odd_on_interval odd75 (by omega) (by omega)
              · exact odd_on_interval odd76 (by omega) (by omega)
          · by_cases h79 : i < 2528
            · by_cases h78 : i < 2496
              · exact odd_on_interval odd77 (by omega) (by omega)
              · exact odd_on_interval odd78 (by omega) (by omega)
            · by_cases h80 : i < 2560
              · exact odd_on_interval odd79 (by omega) (by omega)
              · exact odd_on_interval odd80 (by omega) (by omega)
    · by_cases h94 : i < 3008
      · by_cases h87 : i < 2784
        · by_cases h84 : i < 2688
          · by_cases h82 : i < 2624
            · exact odd_on_interval odd81 (by omega) (by omega)
            · by_cases h83 : i < 2656
              · exact odd_on_interval odd82 (by omega) (by omega)
              · exact odd_on_interval odd83 (by omega) (by omega)
          · by_cases h85 : i < 2720
            · exact odd_on_interval odd84 (by omega) (by omega)
            · by_cases h86 : i < 2752
              · exact odd_on_interval odd85 (by omega) (by omega)
              · exact odd_on_interval odd86 (by omega) (by omega)
        · by_cases h90 : i < 2880
          · by_cases h88 : i < 2816
            · exact odd_on_interval odd87 (by omega) (by omega)
            · by_cases h89 : i < 2848
              · exact odd_on_interval odd88 (by omega) (by omega)
              · exact odd_on_interval odd89 (by omega) (by omega)
          · by_cases h92 : i < 2944
            · by_cases h91 : i < 2912
              · exact odd_on_interval odd90 (by omega) (by omega)
              · exact odd_on_interval odd91 (by omega) (by omega)
            · by_cases h93 : i < 2976
              · exact odd_on_interval odd92 (by omega) (by omega)
              · exact odd_on_interval odd93 (by omega) (by omega)
      · by_cases h101 : i < 3232
        · by_cases h97 : i < 3104
          · by_cases h95 : i < 3040
            · exact odd_on_interval odd94 (by omega) (by omega)
            · by_cases h96 : i < 3072
              · exact odd_on_interval odd95 (by omega) (by omega)
              · exact odd_on_interval odd96 (by omega) (by omega)
          · by_cases h99 : i < 3168
            · by_cases h98 : i < 3136
              · exact odd_on_interval odd97 (by omega) (by omega)
              · exact odd_on_interval odd98 (by omega) (by omega)
            · by_cases h100 : i < 3200
              · exact odd_on_interval odd99 (by omega) (by omega)
              · exact odd_on_interval odd100 (by omega) (by omega)
        · by_cases h104 : i < 3328
          · by_cases h102 : i < 3264
            · exact odd_on_interval odd101 (by omega) (by omega)
            · by_cases h103 : i < 3296
              · exact odd_on_interval odd102 (by omega) (by omega)
              · exact odd_on_interval odd103 (by omega) (by omega)
          · by_cases h106 : i < 3392
            · by_cases h105 : i < 3360
              · exact odd_on_interval odd104 (by omega) (by omega)
              · exact odd_on_interval odd105 (by omega) (by omega)
            · by_cases h107 : i < 3424
              · exact odd_on_interval odd106 (by omega) (by omega)
              · exact odd_on_interval odd107 (by omega) (by omega)
theorem odd_global : (List.range siteCount).filter oddSiteP = [3356] := by
  have eq : (List.range siteCount).filter oddSiteP =
      (List.range siteCount).filter (fun i => i == 3356) := by
    apply List.filter_congr
    intro i h
    exact odd_iff_last i (List.mem_range.mp h)
  exact eq.trans (by decide +kernel)
#print axioms odd_global

end P200.Source
