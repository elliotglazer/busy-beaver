module
public import Q201OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
theorem odd96 : checkOddInterval 3072 32 = true := by decide +kernel
theorem odd97 : checkOddInterval 3104 32 = true := by decide +kernel

end P201.Source
