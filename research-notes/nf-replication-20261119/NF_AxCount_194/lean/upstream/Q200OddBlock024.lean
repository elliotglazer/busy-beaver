module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd24 : checkOddInterval 768 32 = true := by decide +kernel
theorem odd25 : checkOddInterval 800 32 = true := by decide +kernel

end P200.Source
