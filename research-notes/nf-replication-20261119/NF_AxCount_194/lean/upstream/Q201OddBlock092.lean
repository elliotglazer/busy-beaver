module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd92 : checkOddInterval 2944 32 = true := by decide +kernel
theorem odd93 : checkOddInterval 2976 32 = true := by decide +kernel

end P201.Source
