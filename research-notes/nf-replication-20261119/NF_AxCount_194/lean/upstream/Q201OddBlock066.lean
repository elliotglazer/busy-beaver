module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd66 : checkOddInterval 2112 32 = true := by decide +kernel
theorem odd67 : checkOddInterval 2144 32 = true := by decide +kernel

end P201.Source
