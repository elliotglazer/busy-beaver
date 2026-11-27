module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd60 : checkOddInterval 1920 32 = true := by decide +kernel
theorem odd61 : checkOddInterval 1952 32 = true := by decide +kernel

end P200.Source
