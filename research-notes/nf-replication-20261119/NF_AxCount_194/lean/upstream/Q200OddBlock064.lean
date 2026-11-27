module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd64 : checkOddInterval 2048 32 = true := by decide +kernel
theorem odd65 : checkOddInterval 2080 32 = true := by decide +kernel

end P200.Source
