module
public import P200ArithmeticPhases
public meta import P200ArithmeticPhases
public import GroupArith0000
public import GroupArith0024
public import GroupArith0048
public import GroupArith0072
public import GroupArith0096
public import GroupArith0120
public import GroupArith0144
public import GroupArith0168
public import GroupArith0192
public import GroupArith0216
public import GroupArith0240
public import GroupArith0264
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Phase
open NF210 NF210.TM
theorem all_checked (i ph : Nat) (hi : i < 3446) (hp : ph < 4) : checkOne i ph = true := by
  by_cases h1728 : i < 1728
  ·
    by_cases h864 : i < 864
    ·
      by_cases h288 : i < 288
      ·
        exact GroupArith0000 i ph (by omega) (by omega) hp
      ·
        by_cases h576 : i < 576
        ·
          exact GroupArith0024 i ph (by omega) (by omega) hp
        ·
          exact GroupArith0048 i ph (by omega) (by omega) hp
    ·
      by_cases h1152 : i < 1152
      ·
        exact GroupArith0072 i ph (by omega) (by omega) hp
      ·
        by_cases h1440 : i < 1440
        ·
          exact GroupArith0096 i ph (by omega) (by omega) hp
        ·
          exact GroupArith0120 i ph (by omega) (by omega) hp
  ·
    by_cases h2592 : i < 2592
    ·
      by_cases h2016 : i < 2016
      ·
        exact GroupArith0144 i ph (by omega) (by omega) hp
      ·
        by_cases h2304 : i < 2304
        ·
          exact GroupArith0168 i ph (by omega) (by omega) hp
        ·
          exact GroupArith0192 i ph (by omega) (by omega) hp
    ·
      by_cases h2880 : i < 2880
      ·
        exact GroupArith0216 i ph (by omega) (by omega) hp
      ·
        by_cases h3168 : i < 3168
        ·
          exact GroupArith0240 i ph (by omega) (by omega) hp
        ·
          exact GroupArith0264 i ph (by omega) (by omega) hp
/-- Every active arithmetic decoder phase is a literal run on every
two-sided tape with the stated finite prefix at any origin. -/
theorem all_arithmetic_dispatch (i ph : Nat) (hi : i < 3446) (hp : ph < 4)
    (active : enabled (Source.siteAt i) ph = true) (anchor : Int) (outside : Tape) (endBit : Bool := false) :
    let s := Source.siteAt i
    TM.run CS200.Table.machine (elapsed i ph) (NF192.KernelBits.embed (width s) anchor outside (entry s ph endBit)) =
      NF192.KernelBits.embed (width s) anchor outside (finish s ph endBit) :=
  dispatch_of_checked active (all_checked i ph hi hp) anchor outside endBit

end P200.Phase

#print axioms P200.Phase.all_arithmetic_dispatch
