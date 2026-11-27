module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd26 : checkOddInterval 832 32 = true := by decide +kernel
theorem odd27 : checkOddInterval 864 32 = true := by decide +kernel

end P200.Source
