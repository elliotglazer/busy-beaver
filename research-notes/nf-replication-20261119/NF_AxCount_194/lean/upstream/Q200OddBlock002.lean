module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd2 : checkOddInterval 64 32 = true := by decide +kernel
theorem odd3 : checkOddInterval 96 32 = true := by decide +kernel

end P200.Source
