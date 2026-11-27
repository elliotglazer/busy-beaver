module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd104 : checkOddInterval 3328 32 = true := by decide +kernel
theorem odd105 : checkOddInterval 3360 32 = true := by decide +kernel

end P200.Source
