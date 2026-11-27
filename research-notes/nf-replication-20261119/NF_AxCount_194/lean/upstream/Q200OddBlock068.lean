module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd68 : checkOddInterval 2176 32 = true := by decide +kernel
theorem odd69 : checkOddInterval 2208 32 = true := by decide +kernel

end P200.Source
