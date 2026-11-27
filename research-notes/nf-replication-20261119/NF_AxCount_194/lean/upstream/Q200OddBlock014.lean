module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd14 : checkOddInterval 448 32 = true := by decide +kernel
theorem odd15 : checkOddInterval 480 32 = true := by decide +kernel

end P200.Source
