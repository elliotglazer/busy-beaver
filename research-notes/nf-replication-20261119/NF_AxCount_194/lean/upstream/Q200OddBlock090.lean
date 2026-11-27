module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd90 : checkOddInterval 2880 32 = true := by decide +kernel
theorem odd91 : checkOddInterval 2912 32 = true := by decide +kernel

end P200.Source
