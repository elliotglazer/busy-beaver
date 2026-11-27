module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd88 : checkOddInterval 2816 32 = true := by decide +kernel
theorem odd89 : checkOddInterval 2848 32 = true := by decide +kernel

end P200.Source
