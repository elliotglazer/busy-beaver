module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd36 : checkOddInterval 1152 32 = true := by decide +kernel
theorem odd37 : checkOddInterval 1184 32 = true := by decide +kernel

end P201.Source
