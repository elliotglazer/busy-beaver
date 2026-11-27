module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd0 : checkOddInterval 0 32 = true := by decide +kernel
theorem odd1 : checkOddInterval 32 32 = true := by decide +kernel

end P201.Source
