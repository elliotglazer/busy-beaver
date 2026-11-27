module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange384 : checkRange 384 12 = true := by decide +kernel
theorem phaseRange396 : checkRange 396 12 = true := by decide +kernel
theorem phaseRange408 : checkRange 408 12 = true := by decide +kernel
theorem phaseRange420 : checkRange 420 12 = true := by decide +kernel
end P200.Phase
