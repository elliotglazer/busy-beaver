module
public import P199ArithmeticPhases
public import B199PureArith1728
public import B199PureArith1776
public import B199PureArith1824
public import B199PureArith1872
public import B199PureArith1920
public import B199PureArith1968
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0144 (i ph : Nat) (lo : 1728 ≤ i) (hi : i < 2016) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1872 : i < 1872
  ·
    by_cases h1800 : i < 1800
    ·
      by_cases h1764 : i < 1764
      ·
        by_cases h1740 : i < 1740
        ·
          exact checked_in_range phaseRange1728 (by omega) (by omega) hp
        ·
          by_cases h1752 : i < 1752
          ·
            exact checked_in_range phaseRange1740 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1752 (by omega) (by omega) hp
      ·
        by_cases h1776 : i < 1776
        ·
          exact checked_in_range phaseRange1764 (by omega) (by omega) hp
        ·
          by_cases h1788 : i < 1788
          ·
            exact checked_in_range phaseRange1776 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1788 (by omega) (by omega) hp
    ·
      by_cases h1836 : i < 1836
      ·
        by_cases h1812 : i < 1812
        ·
          exact checked_in_range phaseRange1800 (by omega) (by omega) hp
        ·
          by_cases h1824 : i < 1824
          ·
            exact checked_in_range phaseRange1812 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1824 (by omega) (by omega) hp
      ·
        by_cases h1848 : i < 1848
        ·
          exact checked_in_range phaseRange1836 (by omega) (by omega) hp
        ·
          by_cases h1860 : i < 1860
          ·
            exact checked_in_range phaseRange1848 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1860 (by omega) (by omega) hp
  ·
    by_cases h1944 : i < 1944
    ·
      by_cases h1908 : i < 1908
      ·
        by_cases h1884 : i < 1884
        ·
          exact checked_in_range phaseRange1872 (by omega) (by omega) hp
        ·
          by_cases h1896 : i < 1896
          ·
            exact checked_in_range phaseRange1884 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1896 (by omega) (by omega) hp
      ·
        by_cases h1920 : i < 1920
        ·
          exact checked_in_range phaseRange1908 (by omega) (by omega) hp
        ·
          by_cases h1932 : i < 1932
          ·
            exact checked_in_range phaseRange1920 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1932 (by omega) (by omega) hp
    ·
      by_cases h1980 : i < 1980
      ·
        by_cases h1956 : i < 1956
        ·
          exact checked_in_range phaseRange1944 (by omega) (by omega) hp
        ·
          by_cases h1968 : i < 1968
          ·
            exact checked_in_range phaseRange1956 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange1968 (by omega) (by omega) hp
      ·
        by_cases h1992 : i < 1992
        ·
          exact checked_in_range phaseRange1980 (by omega) (by omega) hp
        ·
          by_cases h2004 : i < 2004
          ·
            exact checked_in_range phaseRange1992 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2004 (by omega) (by omega) hp
end P199.Phase
