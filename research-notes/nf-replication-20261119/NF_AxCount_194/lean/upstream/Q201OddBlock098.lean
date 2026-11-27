module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd98 : checkOddInterval 3136 32 = true := by decide +kernel
theorem odd99 : checkOddInterval 3168 32 = true := by decide +kernel

end P201.Source
