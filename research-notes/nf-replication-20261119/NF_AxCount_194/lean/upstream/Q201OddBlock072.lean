module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd72 : checkOddInterval 2304 32 = true := by decide +kernel
theorem odd73 : checkOddInterval 2336 32 = true := by decide +kernel

end P201.Source
