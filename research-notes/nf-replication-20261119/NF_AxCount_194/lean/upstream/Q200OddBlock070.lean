module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd70 : checkOddInterval 2240 32 = true := by decide +kernel
theorem odd71 : checkOddInterval 2272 32 = true := by decide +kernel

end P200.Source
