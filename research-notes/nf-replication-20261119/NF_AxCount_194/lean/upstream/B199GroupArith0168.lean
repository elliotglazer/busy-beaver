module
public import P199ArithmeticPhases
public import B199PureArith2016
public import B199PureArith2064
public import B199PureArith2112
public import B199PureArith2160
public import B199PureArith2208
public import B199PureArith2256
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0168 (i ph : Nat) (lo : 2016 ≤ i) (hi : i < 2304) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h2160 : i < 2160
  ·
    by_cases h2088 : i < 2088
    ·
      by_cases h2052 : i < 2052
      ·
        by_cases h2028 : i < 2028
        ·
          exact checked_in_range phaseRange2016 (by omega) (by omega) hp
        ·
          by_cases h2040 : i < 2040
          ·
            exact checked_in_range phaseRange2028 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2040 (by omega) (by omega) hp
      ·
        by_cases h2064 : i < 2064
        ·
          exact checked_in_range phaseRange2052 (by omega) (by omega) hp
        ·
          by_cases h2076 : i < 2076
          ·
            exact checked_in_range phaseRange2064 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2076 (by omega) (by omega) hp
    ·
      by_cases h2124 : i < 2124
      ·
        by_cases h2100 : i < 2100
        ·
          exact checked_in_range phaseRange2088 (by omega) (by omega) hp
        ·
          by_cases h2112 : i < 2112
          ·
            exact checked_in_range phaseRange2100 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2112 (by omega) (by omega) hp
      ·
        by_cases h2136 : i < 2136
        ·
          exact checked_in_range phaseRange2124 (by omega) (by omega) hp
        ·
          by_cases h2148 : i < 2148
          ·
            exact checked_in_range phaseRange2136 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2148 (by omega) (by omega) hp
  ·
    by_cases h2232 : i < 2232
    ·
      by_cases h2196 : i < 2196
      ·
        by_cases h2172 : i < 2172
        ·
          exact checked_in_range phaseRange2160 (by omega) (by omega) hp
        ·
          by_cases h2184 : i < 2184
          ·
            exact checked_in_range phaseRange2172 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2184 (by omega) (by omega) hp
      ·
        by_cases h2208 : i < 2208
        ·
          exact checked_in_range phaseRange2196 (by omega) (by omega) hp
        ·
          by_cases h2220 : i < 2220
          ·
            exact checked_in_range phaseRange2208 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2220 (by omega) (by omega) hp
    ·
      by_cases h2268 : i < 2268
      ·
        by_cases h2244 : i < 2244
        ·
          exact checked_in_range phaseRange2232 (by omega) (by omega) hp
        ·
          by_cases h2256 : i < 2256
          ·
            exact checked_in_range phaseRange2244 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2256 (by omega) (by omega) hp
      ·
        by_cases h2280 : i < 2280
        ·
          exact checked_in_range phaseRange2268 (by omega) (by omega) hp
        ·
          by_cases h2292 : i < 2292
          ·
            exact checked_in_range phaseRange2280 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange2292 (by omega) (by omega) hp
end P199.Phase
