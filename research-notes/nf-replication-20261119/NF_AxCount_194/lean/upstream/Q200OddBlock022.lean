module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd22 : checkOddInterval 704 32 = true := by decide +kernel
theorem odd23 : checkOddInterval 736 32 = true := by decide +kernel

end P200.Source
