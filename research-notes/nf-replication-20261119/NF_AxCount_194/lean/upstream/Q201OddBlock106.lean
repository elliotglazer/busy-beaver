module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd106 : checkOddInterval 3392 32 = true := by decide +kernel
theorem odd107 : checkOddInterval 3424 22 = true := by decide +kernel

end P201.Source
