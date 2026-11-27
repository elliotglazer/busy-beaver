module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd54 : checkOddInterval 1728 32 = true := by decide +kernel
theorem odd55 : checkOddInterval 1760 32 = true := by decide +kernel

end P200.Source
