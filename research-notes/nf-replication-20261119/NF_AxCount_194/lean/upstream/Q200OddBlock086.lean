module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd86 : checkOddInterval 2752 32 = true := by decide +kernel
theorem odd87 : checkOddInterval 2784 32 = true := by decide +kernel

end P200.Source
