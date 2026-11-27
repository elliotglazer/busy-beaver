module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd94 : checkOddInterval 3008 32 = true := by decide +kernel
theorem odd95 : checkOddInterval 3040 32 = true := by decide +kernel

end P201.Source
