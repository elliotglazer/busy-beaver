module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1152 : checkRange 1152 12 = true := by decide +kernel
theorem phaseRange1164 : checkRange 1164 12 = true := by decide +kernel
theorem phaseRange1176 : checkRange 1176 12 = true := by decide +kernel
theorem phaseRange1188 : checkRange 1188 12 = true := by decide +kernel
end P200.Phase
