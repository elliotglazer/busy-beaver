module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd106 : checkOddInterval 3392 32 = true := by decide +kernel
theorem odd107 : checkOddInterval 3424 22 = true := by decide +kernel

end P200.Source
