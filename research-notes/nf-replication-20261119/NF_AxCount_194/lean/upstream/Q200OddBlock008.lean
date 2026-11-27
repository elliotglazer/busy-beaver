module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd8 : checkOddInterval 256 32 = true := by decide +kernel
theorem odd9 : checkOddInterval 288 32 = true := by decide +kernel

end P200.Source
