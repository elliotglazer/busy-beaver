module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd52 : checkOddInterval 1664 32 = true := by decide +kernel
theorem odd53 : checkOddInterval 1696 32 = true := by decide +kernel

end P200.Source
