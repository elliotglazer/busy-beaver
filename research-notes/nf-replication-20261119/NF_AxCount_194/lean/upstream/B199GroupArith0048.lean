module
public import P199ArithmeticPhases
public import B199PureArith0576
public import B199PureArith0624
public import B199PureArith0672
public import B199PureArith0720
public import B199PureArith0768
public import B199PureArith0816
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0048 (i ph : Nat) (lo : 576 ≤ i) (hi : i < 864) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h720 : i < 720
  ·
    by_cases h648 : i < 648
    ·
      by_cases h612 : i < 612
      ·
        by_cases h588 : i < 588
        ·
          exact checked_in_range phaseRange576 (by omega) (by omega) hp
        ·
          by_cases h600 : i < 600
          ·
            exact checked_in_range phaseRange588 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange600 (by omega) (by omega) hp
      ·
        by_cases h624 : i < 624
        ·
          exact checked_in_range phaseRange612 (by omega) (by omega) hp
        ·
          by_cases h636 : i < 636
          ·
            exact checked_in_range phaseRange624 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange636 (by omega) (by omega) hp
    ·
      by_cases h684 : i < 684
      ·
        by_cases h660 : i < 660
        ·
          exact checked_in_range phaseRange648 (by omega) (by omega) hp
        ·
          by_cases h672 : i < 672
          ·
            exact checked_in_range phaseRange660 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange672 (by omega) (by omega) hp
      ·
        by_cases h696 : i < 696
        ·
          exact checked_in_range phaseRange684 (by omega) (by omega) hp
        ·
          by_cases h708 : i < 708
          ·
            exact checked_in_range phaseRange696 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange708 (by omega) (by omega) hp
  ·
    by_cases h792 : i < 792
    ·
      by_cases h756 : i < 756
      ·
        by_cases h732 : i < 732
        ·
          exact checked_in_range phaseRange720 (by omega) (by omega) hp
        ·
          by_cases h744 : i < 744
          ·
            exact checked_in_range phaseRange732 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange744 (by omega) (by omega) hp
      ·
        by_cases h768 : i < 768
        ·
          exact checked_in_range phaseRange756 (by omega) (by omega) hp
        ·
          by_cases h780 : i < 780
          ·
            exact checked_in_range phaseRange768 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange780 (by omega) (by omega) hp
    ·
      by_cases h828 : i < 828
      ·
        by_cases h804 : i < 804
        ·
          exact checked_in_range phaseRange792 (by omega) (by omega) hp
        ·
          by_cases h816 : i < 816
          ·
            exact checked_in_range phaseRange804 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange816 (by omega) (by omega) hp
      ·
        by_cases h840 : i < 840
        ·
          exact checked_in_range phaseRange828 (by omega) (by omega) hp
        ·
          by_cases h852 : i < 852
          ·
            exact checked_in_range phaseRange840 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange852 (by omega) (by omega) hp
end P199.Phase
