module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd36 : checkOddInterval 1152 32 = true := by decide +kernel
theorem odd37 : checkOddInterval 1184 32 = true := by decide +kernel

end P200.Source
