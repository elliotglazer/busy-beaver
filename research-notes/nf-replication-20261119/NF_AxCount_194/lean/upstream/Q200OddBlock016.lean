module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd16 : checkOddInterval 512 32 = true := by decide +kernel
theorem odd17 : checkOddInterval 544 32 = true := by decide +kernel

end P200.Source
