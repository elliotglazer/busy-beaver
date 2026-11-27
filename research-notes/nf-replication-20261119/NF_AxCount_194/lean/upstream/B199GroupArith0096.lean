module
public import P199ArithmeticPhases
public import B199PureArith1152
public import B199PureArith1200
public import B199PureArith1248
public import B199PureArith1296
public import B199PureArith1344
public import B199PureArith1392
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0096 (i ph : Nat) (lo : 1152 ≤ i) (hi : i < 1440) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1296 : i < 1296
  ·
    by_cases h1224 : i < 1224
    ·
      by_cases h1188 : i < 1188
      ·
        by_cases h1164 : i < 1164
        ·
          exact checked_in_range phaseRange1152 (by omega) (by omega) hp
        ·
          by_cases h1176 : i < 1176
          ·
            exact checked_in_range phaseRange1164 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1176 (by omega) (by omega) hp
      ·
        by_cases h1200 : i < 1200
        ·
          exact checked_in_range phaseRange1188 (by omega) (by omega) hp
        ·
          by_cases h1212 : i < 1212
          ·
            exact checked_in_range phaseRange1200 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1212 (by omega) (by omega) hp
    ·
      by_cases h1260 : i < 1260
      ·
        by_cases h1236 : i < 1236
        ·
          exact checked_in_range phaseRange1224 (by omega) (by omega) hp
        ·
          by_cases h1248 : i < 1248
          ·
            exact checked_in_range phaseRange1236 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1248 (by omega) (by omega) hp
      ·
        by_cases h1272 : i < 1272
        ·
          exact checked_in_range phaseRange1260 (by omega) (by omega) hp
        ·
          by_cases h1284 : i < 1284
          ·
            exact checked_in_range phaseRange1272 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1284 (by omega) (by omega) hp
  ·
    by_cases h1368 : i < 1368
    ·
      by_cases h1332 : i < 1332
      ·
        by_cases h1308 : i < 1308
        ·
          exact checked_in_range phaseRange1296 (by omega) (by omega) hp
        ·
          by_cases h1320 : i < 1320
          ·
            exact checked_in_range phaseRange1308 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1320 (by omega) (by omega) hp
      ·
        by_cases h1344 : i < 1344
        ·
          exact checked_in_range phaseRange1332 (by omega) (by omega) hp
        ·
          by_cases h1356 : i < 1356
          ·
            exact checked_in_range phaseRange1344 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1356 (by omega) (by omega) hp
    ·
      by_cases h1404 : i < 1404
      ·
        by_cases h1380 : i < 1380
        ·
          exact checked_in_range phaseRange1368 (by omega) (by omega) hp
        ·
          by_cases h1392 : i < 1392
          ·
            exact checked_in_range phaseRange1380 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1392 (by omega) (by omega) hp
      ·
        by_cases h1416 : i < 1416
        ·
          exact checked_in_range phaseRange1404 (by omega) (by omega) hp
        ·
          by_cases h1428 : i < 1428
          ·
            exact checked_in_range phaseRange1416 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1428 (by omega) (by omega) hp
end P199.Phase
