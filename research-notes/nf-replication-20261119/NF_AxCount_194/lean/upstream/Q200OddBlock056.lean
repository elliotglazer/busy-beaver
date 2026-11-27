module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd56 : checkOddInterval 1792 32 = true := by decide +kernel
theorem odd57 : checkOddInterval 1824 32 = true := by decide +kernel

end P200.Source
