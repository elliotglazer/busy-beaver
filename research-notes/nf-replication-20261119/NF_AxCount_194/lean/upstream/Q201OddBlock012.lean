module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd12 : checkOddInterval 384 32 = true := by decide +kernel
theorem odd13 : checkOddInterval 416 32 = true := by decide +kernel

end P201.Source
