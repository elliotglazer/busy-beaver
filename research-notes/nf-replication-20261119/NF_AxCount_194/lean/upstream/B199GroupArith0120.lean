module
public import P199ArithmeticPhases
public import B199PureArith1440
public import B199PureArith1488
public import B199PureArith1536
public import B199PureArith1584
public import B199PureArith1632
public import B199PureArith1680
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0120 (i ph : Nat) (lo : 1440 ≤ i) (hi : i < 1728) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1584 : i < 1584
  ·
    by_cases h1512 : i < 1512
    ·
      by_cases h1476 : i < 1476
      ·
        by_cases h1452 : i < 1452
        ·
          exact checked_in_range phaseRange1440 (by omega) (by omega) hp
        ·
          by_cases h1464 : i < 1464
          ·
            exact checked_in_range phaseRange1452 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1464 (by omega) (by omega) hp
      ·
        by_cases h1488 : i < 1488
        ·
          exact checked_in_range phaseRange1476 (by omega) (by omega) hp
        ·
          by_cases h1500 : i < 1500
          ·
            exact checked_in_range phaseRange1488 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1500 (by omega) (by omega) hp
    ·
      by_cases h1548 : i < 1548
      ·
        by_cases h1524 : i < 1524
        ·
          exact checked_in_range phaseRange1512 (by omega) (by omega) hp
        ·
          by_cases h1536 : i < 1536
          ·
            exact checked_in_range phaseRange1524 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1536 (by omega) (by omega) hp
      ·
        by_cases h1560 : i < 1560
        ·
          exact checked_in_range phaseRange1548 (by omega) (by omega) hp
        ·
          by_cases h1572 : i < 1572
          ·
            exact checked_in_range phaseRange1560 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1572 (by omega) (by omega) hp
  ·
    by_cases h1656 : i < 1656
    ·
      by_cases h1620 : i < 1620
      ·
        by_cases h1596 : i < 1596
        ·
          exact checked_in_range phaseRange1584 (by omega) (by omega) hp
        ·
          by_cases h1608 : i < 1608
          ·
            exact checked_in_range phaseRange1596 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1608 (by omega) (by omega) hp
      ·
        by_cases h1632 : i < 1632
        ·
          exact checked_in_range phaseRange1620 (by omega) (by omega) hp
        ·
          by_cases h1644 : i < 1644
          ·
            exact checked_in_range phaseRange1632 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1644 (by omega) (by omega) hp
    ·
      by_cases h1692 : i < 1692
      ·
        by_cases h1668 : i < 1668
        ·
          exact checked_in_range phaseRange1656 (by omega) (by omega) hp
        ·
          by_cases h1680 : i < 1680
          ·
            exact checked_in_range phaseRange1668 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1680 (by omega) (by omega) hp
      ·
        by_cases h1704 : i < 1704
        ·
          exact checked_in_range phaseRange1692 (by omega) (by omega) hp
        ·
          by_cases h1716 : i < 1716
          ·
            exact checked_in_range phaseRange1704 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1716 (by omega) (by omega) hp
end P199.Phase
