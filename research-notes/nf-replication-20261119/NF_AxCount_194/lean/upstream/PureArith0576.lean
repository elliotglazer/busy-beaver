module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange576 : checkRange 576 12 = true := by decide +kernel
theorem phaseRange588 : checkRange 588 12 = true := by decide +kernel
theorem phaseRange600 : checkRange 600 12 = true := by decide +kernel
theorem phaseRange612 : checkRange 612 12 = true := by decide +kernel
end P200.Phase
