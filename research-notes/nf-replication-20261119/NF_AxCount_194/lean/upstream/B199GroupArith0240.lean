module
public import P199ArithmeticPhases
public import B199PureArith2880
public import B199PureArith2928
public import B199PureArith2976
public import B199PureArith3024
public import B199PureArith3072
public import B199PureArith3120
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0240 (i ph : Nat) (lo : 2880 ≤ i) (hi : i < 3168) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h3024 : i < 3024
  ·
    by_cases h2952 : i < 2952
    ·
      by_cases h2916 : i < 2916
      ·
        by_cases h2892 : i < 2892
        ·
          exact checked_in_range phaseRange2880 (by omega) (by omega) hp
        ·
          by_cases h2904 : i < 2904
          ·
            exact checked_in_range phaseRange2892 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2904 (by omega) (by omega) hp
      ·
        by_cases h2928 : i < 2928
        ·
          exact checked_in_range phaseRange2916 (by omega) (by omega) hp
        ·
          by_cases h2940 : i < 2940
          ·
            exact checked_in_range phaseRange2928 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2940 (by omega) (by omega) hp
    ·
      by_cases h2988 : i < 2988
      ·
        by_cases h2964 : i < 2964
        ·
          exact checked_in_range phaseRange2952 (by omega) (by omega) hp
        ·
          by_cases h2976 : i < 2976
          ·
            exact checked_in_range phaseRange2964 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2976 (by omega) (by omega) hp
      ·
        by_cases h3000 : i < 3000
        ·
          exact checked_in_range phaseRange2988 (by omega) (by omega) hp
        ·
          by_cases h3012 : i < 3012
          ·
            exact checked_in_range phaseRange3000 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3012 (by omega) (by omega) hp
  ·
    by_cases h3096 : i < 3096
    ·
      by_cases h3060 : i < 3060
      ·
        by_cases h3036 : i < 3036
        ·
          exact checked_in_range phaseRange3024 (by omega) (by omega) hp
        ·
          by_cases h3048 : i < 3048
          ·
            exact checked_in_range phaseRange3036 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3048 (by omega) (by omega) hp
      ·
        by_cases h3072 : i < 3072
        ·
          exact checked_in_range phaseRange3060 (by omega) (by omega) hp
        ·
          by_cases h3084 : i < 3084
          ·
            exact checked_in_range phaseRange3072 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3084 (by omega) (by omega) hp
    ·
      by_cases h3132 : i < 3132
      ·
        by_cases h3108 : i < 3108
        ·
          exact checked_in_range phaseRange3096 (by omega) (by omega) hp
        ·
          by_cases h3120 : i < 3120
          ·
            exact checked_in_range phaseRange3108 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3120 (by omega) (by omega) hp
      ·
        by_cases h3144 : i < 3144
        ·
          exact checked_in_range phaseRange3132 (by omega) (by omega) hp
        ·
          by_cases h3156 : i < 3156
          ·
            exact checked_in_range phaseRange3144 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3156 (by omega) (by omega) hp
end P199.Phase
