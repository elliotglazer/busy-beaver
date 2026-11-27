module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1536 : checkRange 1536 12 = true := by decide +kernel
theorem phaseRange1548 : checkRange 1548 12 = true := by decide +kernel
theorem phaseRange1560 : checkRange 1560 12 = true := by decide +kernel
theorem phaseRange1572 : checkRange 1572 12 = true := by decide +kernel
end P200.Phase
