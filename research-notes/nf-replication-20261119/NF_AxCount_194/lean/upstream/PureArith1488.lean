module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1488 : checkRange 1488 12 = true := by decide +kernel
theorem phaseRange1500 : checkRange 1500 12 = true := by decide +kernel
theorem phaseRange1512 : checkRange 1512 12 = true := by decide +kernel
theorem phaseRange1524 : checkRange 1524 12 = true := by decide +kernel
end P200.Phase
