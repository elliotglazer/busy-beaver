module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd74 : checkOddInterval 2368 32 = true := by decide +kernel
theorem odd75 : checkOddInterval 2400 32 = true := by decide +kernel

end P200.Source
