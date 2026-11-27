module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd76 : checkOddInterval 2432 32 = true := by decide +kernel
theorem odd77 : checkOddInterval 2464 32 = true := by decide +kernel

end P200.Source
