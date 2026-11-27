module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd84 : checkOddInterval 2688 32 = true := by decide +kernel
theorem odd85 : checkOddInterval 2720 32 = true := by decide +kernel

end P200.Source
