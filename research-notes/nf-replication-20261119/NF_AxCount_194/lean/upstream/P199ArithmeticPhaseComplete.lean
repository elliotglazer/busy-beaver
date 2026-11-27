module
public import P199ArithmeticPhases
public meta import P199ArithmeticPhases
public import B199GroupArith0000
public import B199GroupArith0024
public import B199GroupArith0048
public import B199GroupArith0072
public import B199GroupArith0096
public import B199GroupArith0120
public import B199GroupArith0144
public import B199GroupArith0168
public import B199GroupArith0192
public import B199GroupArith0216
public import B199GroupArith0240
public import B199GroupArith0264
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P199.Phase
open NF210 NF210.TM
theorem all_checked (i ph : Nat) (hi : i < 3446) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1728 : i < 1728
  ·
    by_cases h864 : i < 864
    ·
      by_cases h288 : i < 288
      ·
        exact B199GroupArith0000 i ph (by omega) (by omega) hp
      ·
        by_cases h576 : i < 576
        ·
          exact B199GroupArith0024 i ph (by omega) (by omega) hp
        ·
          exact B199GroupArith0048 i ph (by omega) (by omega) hp
    ·
      by_cases h1152 : i < 1152
      ·
        exact B199GroupArith0072 i ph (by omega) (by omega) hp
      ·
        by_cases h1440 : i < 1440
        ·
          exact B199GroupArith0096 i ph (by omega) (by omega) hp
        ·
          exact B199GroupArith0120 i ph (by omega) (by omega) hp
  ·
    by_cases h2592 : i < 2592
    ·
      by_cases h2016 : i < 2016
      ·
        exact B199GroupArith0144 i ph (by omega) (by omega) hp
      ·
        by_cases h2304 : i < 2304
        ·
          exact B199GroupArith0168 i ph (by omega) (by omega) hp
        ·
          exact B199GroupArith0192 i ph (by omega) (by omega) hp
    ·
      by_cases h2880 : i < 2880
      ·
        exact B199GroupArith0216 i ph (by omega) (by omega) hp
      ·
        by_cases h3168 : i < 3168
        ·
          exact B199GroupArith0240 i ph (by omega) (by omega) hp
        ·
          exact B199GroupArith0264 i ph (by omega) (by omega) hp
/-- Every active arithmetic decoder phase is a literal run on every
two-sided tape with the stated finite prefix at any origin. -/
theorem all_arithmetic_dispatch (i ph : Nat) (hi : i < 3446) (hp : ph < 4)
    (active : enabled (Source.siteAt i) ph = true) (anchor : Int) (outside : Tape) (endBit : Bool := false) :
    let s := Source.siteAt i
    TM.run CS199.Table.machine (elapsed i ph) (NF192.KernelBits.embed (width s) anchor outside (entry s ph endBit)) =
      NF192.KernelBits.embed (width s) anchor outside (finish s ph endBit) :=
  dispatch_of_checked active (all_checked i ph hi hp) anchor outside endBit

end P199.Phase

#print axioms P199.Phase.all_arithmetic_dispatch
