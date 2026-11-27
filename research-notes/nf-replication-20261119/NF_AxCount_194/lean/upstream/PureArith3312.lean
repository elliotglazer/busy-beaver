module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange3312 : checkRange 3312 12 = true := by decide +kernel
theorem phaseRange3324 : checkRange 3324 12 = true := by decide +kernel
theorem phaseRange3336 : checkRange 3336 12 = true := by decide +kernel
theorem phaseRange3348 : checkRange 3348 12 = true := by decide +kernel
end P200.Phase
