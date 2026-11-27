module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd94 : checkOddInterval 3008 32 = true := by decide +kernel
theorem odd95 : checkOddInterval 3040 32 = true := by decide +kernel

end P200.Source
