module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd6 : checkOddInterval 192 32 = true := by decide +kernel
theorem odd7 : checkOddInterval 224 32 = true := by decide +kernel

end P200.Source
