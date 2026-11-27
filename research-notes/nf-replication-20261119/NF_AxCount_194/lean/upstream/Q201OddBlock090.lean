module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd90 : checkOddInterval 2880 32 = true := by decide +kernel
theorem odd91 : checkOddInterval 2912 32 = true := by decide +kernel

end P201.Source
