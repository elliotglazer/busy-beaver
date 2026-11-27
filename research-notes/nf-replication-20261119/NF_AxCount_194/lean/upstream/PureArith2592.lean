module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2592 : checkRange 2592 12 = true := by decide +kernel
theorem phaseRange2604 : checkRange 2604 12 = true := by decide +kernel
theorem phaseRange2616 : checkRange 2616 12 = true := by decide +kernel
theorem phaseRange2628 : checkRange 2628 12 = true := by decide +kernel
end P200.Phase
