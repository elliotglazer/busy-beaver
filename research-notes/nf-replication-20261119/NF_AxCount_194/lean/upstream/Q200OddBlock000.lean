module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd0 : checkOddInterval 0 32 = true := by decide +kernel
theorem odd1 : checkOddInterval 32 32 = true := by decide +kernel

end P200.Source
