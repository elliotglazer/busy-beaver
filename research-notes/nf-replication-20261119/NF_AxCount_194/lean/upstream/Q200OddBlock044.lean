module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd44 : checkOddInterval 1408 32 = true := by decide +kernel
theorem odd45 : checkOddInterval 1440 32 = true := by decide +kernel

end P200.Source
