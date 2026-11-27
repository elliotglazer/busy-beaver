module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd82 : checkOddInterval 2624 32 = true := by decide +kernel
theorem odd83 : checkOddInterval 2656 32 = true := by decide +kernel

end P201.Source
