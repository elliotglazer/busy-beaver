module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange432 : checkRange 432 12 = true := by decide +kernel
theorem phaseRange444 : checkRange 444 12 = true := by decide +kernel
theorem phaseRange456 : checkRange 456 12 = true := by decide +kernel
theorem phaseRange468 : checkRange 468 12 = true := by decide +kernel
end P200.Phase
