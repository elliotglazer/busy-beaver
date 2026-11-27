module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd58 : checkOddInterval 1856 32 = true := by decide +kernel
theorem odd59 : checkOddInterval 1888 32 = true := by decide +kernel

end P200.Source
