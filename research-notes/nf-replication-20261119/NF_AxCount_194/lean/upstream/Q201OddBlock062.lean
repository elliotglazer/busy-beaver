module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd62 : checkOddInterval 1984 32 = true := by decide +kernel
theorem odd63 : checkOddInterval 2016 32 = true := by decide +kernel

end P201.Source
