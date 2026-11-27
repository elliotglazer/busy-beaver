module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd12 : checkOddInterval 384 32 = true := by decide +kernel
theorem odd13 : checkOddInterval 416 32 = true := by decide +kernel

end P200.Source
