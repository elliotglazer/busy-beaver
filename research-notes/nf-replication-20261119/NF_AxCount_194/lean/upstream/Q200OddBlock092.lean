module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd92 : checkOddInterval 2944 32 = true := by decide +kernel
theorem odd93 : checkOddInterval 2976 32 = true := by decide +kernel

end P200.Source
