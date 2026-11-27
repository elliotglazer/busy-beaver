module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd86 : checkOddInterval 2752 32 = true := by decide +kernel
theorem odd87 : checkOddInterval 2784 32 = true := by decide +kernel

end P201.Source
