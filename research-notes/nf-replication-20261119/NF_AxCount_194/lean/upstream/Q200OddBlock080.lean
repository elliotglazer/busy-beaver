module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd80 : checkOddInterval 2560 32 = true := by decide +kernel
theorem odd81 : checkOddInterval 2592 32 = true := by decide +kernel

end P200.Source
