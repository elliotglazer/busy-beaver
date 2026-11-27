module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd40 : checkOddInterval 1280 32 = true := by decide +kernel
theorem odd41 : checkOddInterval 1312 32 = true := by decide +kernel

end P201.Source
