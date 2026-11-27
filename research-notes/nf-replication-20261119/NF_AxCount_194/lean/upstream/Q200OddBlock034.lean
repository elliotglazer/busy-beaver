module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd34 : checkOddInterval 1088 32 = true := by decide +kernel
theorem odd35 : checkOddInterval 1120 32 = true := by decide +kernel

end P200.Source
