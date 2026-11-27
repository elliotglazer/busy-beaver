module
public import P199ArithmeticPhases
public import B199PureArith0288
public import B199PureArith0336
public import B199PureArith0384
public import B199PureArith0432
public import B199PureArith0480
public import B199PureArith0528
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0024 (i ph : Nat) (lo : 288 ≤ i) (hi : i < 576) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h432 : i < 432
  ·
    by_cases h360 : i < 360
    ·
      by_cases h324 : i < 324
      ·
        by_cases h300 : i < 300
        ·
          exact checked_in_range phaseRange288 (by omega) (by omega) hp
        ·
          by_cases h312 : i < 312
          ·
            exact checked_in_range phaseRange300 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange312 (by omega) (by omega) hp
      ·
        by_cases h336 : i < 336
        ·
          exact checked_in_range phaseRange324 (by omega) (by omega) hp
        ·
          by_cases h348 : i < 348
          ·
            exact checked_in_range phaseRange336 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange348 (by omega) (by omega) hp
    ·
      by_cases h396 : i < 396
      ·
        by_cases h372 : i < 372
        ·
          exact checked_in_range phaseRange360 (by omega) (by omega) hp
        ·
          by_cases h384 : i < 384
          ·
            exact checked_in_range phaseRange372 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange384 (by omega) (by omega) hp
      ·
        by_cases h408 : i < 408
        ·
          exact checked_in_range phaseRange396 (by omega) (by omega) hp
        ·
          by_cases h420 : i < 420
          ·
            exact checked_in_range phaseRange408 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange420 (by omega) (by omega) hp
  ·
    by_cases h504 : i < 504
    ·
      by_cases h468 : i < 468
      ·
        by_cases h444 : i < 444
        ·
          exact checked_in_range phaseRange432 (by omega) (by omega) hp
        ·
          by_cases h456 : i < 456
          ·
            exact checked_in_range phaseRange444 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange456 (by omega) (by omega) hp
      ·
        by_cases h480 : i < 480
        ·
          exact checked_in_range phaseRange468 (by omega) (by omega) hp
        ·
          by_cases h492 : i < 492
          ·
            exact checked_in_range phaseRange480 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange492 (by omega) (by omega) hp
    ·
      by_cases h540 : i < 540
      ·
        by_cases h516 : i < 516
        ·
          exact checked_in_range phaseRange504 (by omega) (by omega) hp
        ·
          by_cases h528 : i < 528
          ·
            exact checked_in_range phaseRange516 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange528 (by omega) (by omega) hp
      ·
        by_cases h552 : i < 552
        ·
          exact checked_in_range phaseRange540 (by omega) (by omega) hp
        ·
          by_cases h564 : i < 564
          ·
            exact checked_in_range phaseRange552 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange564 (by omega) (by omega) hp
end P199.Phase
