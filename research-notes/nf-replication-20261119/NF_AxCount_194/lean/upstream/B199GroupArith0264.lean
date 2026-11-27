module
public import P199ArithmeticPhases
public import B199PureArith3168
public import B199PureArith3216
public import B199PureArith3264
public import B199PureArith3312
public import B199PureArith3360
public import B199PureArith3408
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0264 (i ph : Nat) (lo : 3168 ≤ i) (hi : i < 3446) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h3312 : i < 3312
  ·
    by_cases h3240 : i < 3240
    ·
      by_cases h3204 : i < 3204
      ·
        by_cases h3180 : i < 3180
        ·
          exact checked_in_range phaseRange3168 (by omega) (by omega) hp
        ·
          by_cases h3192 : i < 3192
          ·
            exact checked_in_range phaseRange3180 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3192 (by omega) (by omega) hp
      ·
        by_cases h3216 : i < 3216
        ·
          exact checked_in_range phaseRange3204 (by omega) (by omega) hp
        ·
          by_cases h3228 : i < 3228
          ·
            exact checked_in_range phaseRange3216 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3228 (by omega) (by omega) hp
    ·
      by_cases h3276 : i < 3276
      ·
        by_cases h3252 : i < 3252
        ·
          exact checked_in_range phaseRange3240 (by omega) (by omega) hp
        ·
          by_cases h3264 : i < 3264
          ·
            exact checked_in_range phaseRange3252 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3264 (by omega) (by omega) hp
      ·
        by_cases h3288 : i < 3288
        ·
          exact checked_in_range phaseRange3276 (by omega) (by omega) hp
        ·
          by_cases h3300 : i < 3300
          ·
            exact checked_in_range phaseRange3288 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3300 (by omega) (by omega) hp
  ·
    by_cases h3384 : i < 3384
    ·
      by_cases h3348 : i < 3348
      ·
        by_cases h3324 : i < 3324
        ·
          exact checked_in_range phaseRange3312 (by omega) (by omega) hp
        ·
          by_cases h3336 : i < 3336
          ·
            exact checked_in_range phaseRange3324 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3336 (by omega) (by omega) hp
      ·
        by_cases h3360 : i < 3360
        ·
          exact checked_in_range phaseRange3348 (by omega) (by omega) hp
        ·
          by_cases h3372 : i < 3372
          ·
            exact checked_in_range phaseRange3360 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3372 (by omega) (by omega) hp
    ·
      by_cases h3420 : i < 3420
      ·
        by_cases h3396 : i < 3396
        ·
          exact checked_in_range phaseRange3384 (by omega) (by omega) hp
        ·
          by_cases h3408 : i < 3408
          ·
            exact checked_in_range phaseRange3396 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3408 (by omega) (by omega) hp
      ·
        by_cases h3432 : i < 3432
        ·
          exact checked_in_range phaseRange3420 (by omega) (by omega) hp
        ·
          by_cases h3444 : i < 3444
          ·
            exact checked_in_range phaseRange3432 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange3444 (by omega) (by omega) hp
end P199.Phase
