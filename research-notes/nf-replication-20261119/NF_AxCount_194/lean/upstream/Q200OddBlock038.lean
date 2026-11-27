module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd38 : checkOddInterval 1216 32 = true := by decide +kernel
theorem odd39 : checkOddInterval 1248 32 = true := by decide +kernel

end P200.Source
