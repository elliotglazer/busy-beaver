module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd100 : checkOddInterval 3200 32 = true := by decide +kernel
theorem odd101 : checkOddInterval 3232 32 = true := by decide +kernel

end P201.Source
