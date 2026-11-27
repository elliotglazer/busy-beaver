module
public import P199ArithmeticPhases
public import B199PureArith0864
public import B199PureArith0912
public import B199PureArith0960
public import B199PureArith1008
public import B199PureArith1056
public import B199PureArith1104
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0072 (i ph : Nat) (lo : 864 ≤ i) (hi : i < 1152) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1008 : i < 1008
  ·
    by_cases h936 : i < 936
    ·
      by_cases h900 : i < 900
      ·
        by_cases h876 : i < 876
        ·
          exact checked_in_range phaseRange864 (by omega) (by omega) hp
        ·
          by_cases h888 : i < 888
          ·
            exact checked_in_range phaseRange876 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange888 (by omega) (by omega) hp
      ·
        by_cases h912 : i < 912
        ·
          exact checked_in_range phaseRange900 (by omega) (by omega) hp
        ·
          by_cases h924 : i < 924
          ·
            exact checked_in_range phaseRange912 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange924 (by omega) (by omega) hp
    ·
      by_cases h972 : i < 972
      ·
        by_cases h948 : i < 948
        ·
          exact checked_in_range phaseRange936 (by omega) (by omega) hp
        ·
          by_cases h960 : i < 960
          ·
            exact checked_in_range phaseRange948 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange960 (by omega) (by omega) hp
      ·
        by_cases h984 : i < 984
        ·
          exact checked_in_range phaseRange972 (by omega) (by omega) hp
        ·
          by_cases h996 : i < 996
          ·
            exact checked_in_range phaseRange984 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange996 (by omega) (by omega) hp
  ·
    by_cases h1080 : i < 1080
    ·
      by_cases h1044 : i < 1044
      ·
        by_cases h1020 : i < 1020
        ·
          exact checked_in_range phaseRange1008 (by omega) (by omega) hp
        ·
          by_cases h1032 : i < 1032
          ·
            exact checked_in_range phaseRange1020 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1032 (by omega) (by omega) hp
      ·
        by_cases h1056 : i < 1056
        ·
          exact checked_in_range phaseRange1044 (by omega) (by omega) hp
        ·
          by_cases h1068 : i < 1068
          ·
            exact checked_in_range phaseRange1056 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1068 (by omega) (by omega) hp
    ·
      by_cases h1116 : i < 1116
      ·
        by_cases h1092 : i < 1092
        ·
          exact checked_in_range phaseRange1080 (by omega) (by omega) hp
        ·
          by_cases h1104 : i < 1104
          ·
            exact checked_in_range phaseRange1092 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1104 (by omega) (by omega) hp
      ·
        by_cases h1128 : i < 1128
        ·
          exact checked_in_range phaseRange1116 (by omega) (by omega) hp
        ·
          by_cases h1140 : i < 1140
          ·
            exact checked_in_range phaseRange1128 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1140 (by omega) (by omega) hp
end P199.Phase
