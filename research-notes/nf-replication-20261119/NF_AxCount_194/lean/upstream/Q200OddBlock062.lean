module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd62 : checkOddInterval 1984 32 = true := by decide +kernel
theorem odd63 : checkOddInterval 2016 32 = true := by decide +kernel

end P200.Source
