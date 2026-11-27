module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd100 : checkOddInterval 3200 32 = true := by decide +kernel
theorem odd101 : checkOddInterval 3232 32 = true := by decide +kernel

end P200.Source
