module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd28 : checkOddInterval 896 32 = true := by decide +kernel
theorem odd29 : checkOddInterval 928 32 = true := by decide +kernel

end P200.Source
