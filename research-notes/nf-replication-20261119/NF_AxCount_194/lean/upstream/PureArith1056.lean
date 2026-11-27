module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1056 : checkRange 1056 12 = true := by decide +kernel
theorem phaseRange1068 : checkRange 1068 12 = true := by decide +kernel
theorem phaseRange1080 : checkRange 1080 12 = true := by decide +kernel
theorem phaseRange1092 : checkRange 1092 12 = true := by decide +kernel
end P200.Phase
