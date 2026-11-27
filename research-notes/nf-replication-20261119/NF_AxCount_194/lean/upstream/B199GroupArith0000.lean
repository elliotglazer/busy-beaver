module
public import P199ArithmeticPhases
public import B199PureArith0000
public import B199PureArith0048
public import B199PureArith0096
public import B199PureArith0144
public import B199PureArith0192
public import B199PureArith0240
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem B199GroupArith0000 (i ph : Nat) (lo : 0 ≤ i) (hi : i < 288) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h144 : i < 144
  ·
    by_cases h72 : i < 72
    ·
      by_cases h36 : i < 36
      ·
        by_cases h12 : i < 12
        ·
          exact checked_in_range phaseRange0 (by omega) (by omega) hp
        ·
          by_cases h24 : i < 24
          ·
            exact checked_in_range phaseRange12 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange24 (by omega) (by omega) hp
      ·
        by_cases h48 : i < 48
        ·
          exact checked_in_range phaseRange36 (by omega) (by omega) hp
        ·
          by_cases h60 : i < 60
          ·
            exact checked_in_range phaseRange48 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange60 (by omega) (by omega) hp
    ·
      by_cases h108 : i < 108
      ·
        by_cases h84 : i < 84
        ·
          exact checked_in_range phaseRange72 (by omega) (by omega) hp
        ·
          by_cases h96 : i < 96
          ·
            exact checked_in_range phaseRange84 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange96 (by omega) (by omega) hp
      ·
        by_cases h120 : i < 120
        ·
          exact checked_in_range phaseRange108 (by omega) (by omega) hp
        ·
          by_cases h132 : i < 132
          ·
            exact checked_in_range phaseRange120 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange132 (by omega) (by omega) hp
  ·
    by_cases h216 : i < 216
    ·
      by_cases h180 : i < 180
      ·
        by_cases h156 : i < 156
        ·
          exact checked_in_range phaseRange144 (by omega) (by omega) hp
        ·
          by_cases h168 : i < 168
          ·
            exact checked_in_range phaseRange156 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange168 (by omega) (by omega) hp
      ·
        by_cases h192 : i < 192
        ·
          exact checked_in_range phaseRange180 (by omega) (by omega) hp
        ·
          by_cases h204 : i < 204
          ·
            exact checked_in_range phaseRange192 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange204 (by omega) (by omega) hp
    ·
      by_cases h252 : i < 252
      ·
        by_cases h228 : i < 228
        ·
          exact checked_in_range phaseRange216 (by omega) (by omega) hp
        ·
          by_cases h240 : i < 240
          ·
            exact checked_in_range phaseRange228 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange240 (by omega) (by omega) hp
      ·
        by_cases h264 : i < 264
        ·
          exact checked_in_range phaseRange252 (by omega) (by omega) hp
        ·
          by_cases h276 : i < 276
          ·
            exact checked_in_range phaseRange264 (by omega) (by omega) hp
          ·
            exact checked_in_range phaseRange276 (by omega) (by omega) hp
end P199.Phase
