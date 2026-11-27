module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1584 : checkRange 1584 12 = true := by decide +kernel
theorem phaseRange1596 : checkRange 1596 12 = true := by decide +kernel
theorem phaseRange1608 : checkRange 1608 12 = true := by decide +kernel
theorem phaseRange1620 : checkRange 1620 12 = true := by decide +kernel
end P200.Phase
