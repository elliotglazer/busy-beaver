module
public import Q200OddBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
theorem odd32 : checkOddInterval 1024 32 = true := by decide +kernel
theorem odd33 : checkOddInterval 1056 32 = true := by decide +kernel

end P200.Source
