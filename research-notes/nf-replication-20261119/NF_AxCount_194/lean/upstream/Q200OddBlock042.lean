module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd42 : checkOddInterval 1344 32 = true := by decide +kernel
theorem odd43 : checkOddInterval 1376 32 = true := by decide +kernel

end P200.Source
