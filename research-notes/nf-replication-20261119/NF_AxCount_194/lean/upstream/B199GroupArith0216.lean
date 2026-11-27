module
public import P199ArithmeticPhases
public import B199PureArith2592
public import B199PureArith2640
public import B199PureArith2688
public import B199PureArith2736
public import B199PureArith2784
public import B199PureArith2832
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0216 (i ph : Nat) (lo : 2592 ≤ i) (hi : i < 2880) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h2736 : i < 2736
  ·
    by_cases h2664 : i < 2664
    ·
      by_cases h2628 : i < 2628
      ·
        by_cases h2604 : i < 2604
        ·
          exact checked_in_range phaseRange2592 (by omega) (by omega) hp
        ·
          by_cases h2616 : i < 2616
          ·
            exact checked_in_range phaseRange2604 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2616 (by omega) (by omega) hp
      ·
        by_cases h2640 : i < 2640
        ·
          exact checked_in_range phaseRange2628 (by omega) (by omega) hp
        ·
          by_cases h2652 : i < 2652
          ·
            exact checked_in_range phaseRange2640 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2652 (by omega) (by omega) hp
    ·
      by_cases h2700 : i < 2700
      ·
        by_cases h2676 : i < 2676
        ·
          exact checked_in_range phaseRange2664 (by omega) (by omega) hp
        ·
          by_cases h2688 : i < 2688
          ·
            exact checked_in_range phaseRange2676 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2688 (by omega) (by omega) hp
      ·
        by_cases h2712 : i < 2712
        ·
          exact checked_in_range phaseRange2700 (by omega) (by omega) hp
        ·
          by_cases h2724 : i < 2724
          ·
            exact checked_in_range phaseRange2712 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2724 (by omega) (by omega) hp
  ·
    by_cases h2808 : i < 2808
    ·
      by_cases h2772 : i < 2772
      ·
        by_cases h2748 : i < 2748
        ·
          exact checked_in_range phaseRange2736 (by omega) (by omega) hp
        ·
          by_cases h2760 : i < 2760
          ·
            exact checked_in_range phaseRange2748 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2760 (by omega) (by omega) hp
      ·
        by_cases h2784 : i < 2784
        ·
          exact checked_in_range phaseRange2772 (by omega) (by omega) hp
        ·
          by_cases h2796 : i < 2796
          ·
            exact checked_in_range phaseRange2784 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2796 (by omega) (by omega) hp
    ·
      by_cases h2844 : i < 2844
      ·
        by_cases h2820 : i < 2820
        ·
          exact checked_in_range phaseRange2808 (by omega) (by omega) hp
        ·
          by_cases h2832 : i < 2832
          ·
            exact checked_in_range phaseRange2820 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2832 (by omega) (by omega) hp
      ·
        by_cases h2856 : i < 2856
        ·
          exact checked_in_range phaseRange2844 (by omega) (by omega) hp
        ·
          by_cases h2868 : i < 2868
          ·
            exact checked_in_range phaseRange2856 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2868 (by omega) (by omega) hp
end P199.Phase
