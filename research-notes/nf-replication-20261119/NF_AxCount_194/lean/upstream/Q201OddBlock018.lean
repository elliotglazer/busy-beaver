module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd18 : checkOddInterval 576 32 = true := by decide +kernel
theorem odd19 : checkOddInterval 608 32 = true := by decide +kernel

end P201.Source
