module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd102 : checkOddInterval 3264 32 = true := by decide +kernel
theorem odd103 : checkOddInterval 3296 32 = true := by decide +kernel

end P201.Source
