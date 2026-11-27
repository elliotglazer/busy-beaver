module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd34 : checkOddInterval 1088 32 = true := by decide +kernel
theorem odd35 : checkOddInterval 1120 32 = true := by decide +kernel

end P201.Source
