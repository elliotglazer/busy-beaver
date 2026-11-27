module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd46 : checkOddInterval 1472 32 = true := by decide +kernel
theorem odd47 : checkOddInterval 1504 32 = true := by decide +kernel

end P200.Source
