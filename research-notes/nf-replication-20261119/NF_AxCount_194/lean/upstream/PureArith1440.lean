module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1440 : checkRange 1440 12 = true := by decide +kernel
theorem phaseRange1452 : checkRange 1452 12 = true := by decide +kernel
theorem phaseRange1464 : checkRange 1464 12 = true := by decide +kernel
theorem phaseRange1476 : checkRange 1476 12 = true := by decide +kernel
end P200.Phase
