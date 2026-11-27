module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd6 : checkOddInterval 192 32 = true := by decide +kernel
theorem odd7 : checkOddInterval 224 32 = true := by decide +kernel

end P201.Source
