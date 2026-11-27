module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd52 : checkOddInterval 1664 32 = true := by decide +kernel
theorem odd53 : checkOddInterval 1696 32 = true := by decide +kernel

end P201.Source
