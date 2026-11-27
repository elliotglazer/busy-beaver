module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd16 : checkOddInterval 512 32 = true := by decide +kernel
theorem odd17 : checkOddInterval 544 32 = true := by decide +kernel

end P201.Source
