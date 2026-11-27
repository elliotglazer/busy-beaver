module
public import P199ArithmeticPhases
public import B199PureArith2304
public import B199PureArith2352
public import B199PureArith2400
public import B199PureArith2448
public import B199PureArith2496
public import B199PureArith2544
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0192 (i ph : Nat) (lo : 2304 ≤ i) (hi : i < 2592) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h2448 : i < 2448
  ·
    by_cases h2376 : i < 2376
    ·
      by_cases h2340 : i < 2340
      ·
        by_cases h2316 : i < 2316
        ·
          exact checked_in_range phaseRange2304 (by omega) (by omega) hp
        ·
          by_cases h2328 : i < 2328
          ·
            exact checked_in_range phaseRange2316 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2328 (by omega) (by omega) hp
      ·
        by_cases h2352 : i < 2352
        ·
          exact checked_in_range phaseRange2340 (by omega) (by omega) hp
        ·
          by_cases h2364 : i < 2364
          ·
            exact checked_in_range phaseRange2352 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2364 (by omega) (by omega) hp
    ·
      by_cases h2412 : i < 2412
      ·
        by_cases h2388 : i < 2388
        ·
          exact checked_in_range phaseRange2376 (by omega) (by omega) hp
        ·
          by_cases h2400 : i < 2400
          ·
            exact checked_in_range phaseRange2388 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2400 (by omega) (by omega) hp
      ·
        by_cases h2424 : i < 2424
        ·
          exact checked_in_range phaseRange2412 (by omega) (by omega) hp
        ·
          by_cases h2436 : i < 2436
          ·
            exact checked_in_range phaseRange2424 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2436 (by omega) (by omega) hp
  ·
    by_cases h2520 : i < 2520
    ·
      by_cases h2484 : i < 2484
      ·
        by_cases h2460 : i < 2460
        ·
          exact checked_in_range phaseRange2448 (by omega) (by omega) hp
        ·
          by_cases h2472 : i < 2472
          ·
            exact checked_in_range phaseRange2460 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2472 (by omega) (by omega) hp
      ·
        by_cases h2496 : i < 2496
        ·
          exact checked_in_range phaseRange2484 (by omega) (by omega) hp
        ·
          by_cases h2508 : i < 2508
          ·
            exact checked_in_range phaseRange2496 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2508 (by omega) (by omega) hp
    ·
      by_cases h2556 : i < 2556
      ·
        by_cases h2532 : i < 2532
        ·
          exact checked_in_range phaseRange2520 (by omega) (by omega) hp
        ·
          by_cases h2544 : i < 2544
          ·
            exact checked_in_range phaseRange2532 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2544 (by omega) (by omega) hp
      ·
        by_cases h2568 : i < 2568
        ·
          exact checked_in_range phaseRange2556 (by omega) (by omega) hp
        ·
          by_cases h2580 : i < 2580
          ·
            exact checked_in_range phaseRange2568 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2580 (by omega) (by omega) hp
end P199.Phase
