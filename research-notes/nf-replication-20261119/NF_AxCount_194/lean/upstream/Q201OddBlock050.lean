module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd50 : checkOddInterval 1600 32 = true := by decide +kernel
theorem odd51 : checkOddInterval 1632 32 = true := by decide +kernel

end P201.Source
