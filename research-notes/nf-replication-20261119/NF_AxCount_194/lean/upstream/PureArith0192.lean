module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange192 : checkRange 192 12 = true := by decide +kernel
theorem phaseRange204 : checkRange 204 12 = true := by decide +kernel
theorem phaseRange216 : checkRange 216 12 = true := by decide +kernel
theorem phaseRange228 : checkRange 228 12 = true := by decide +kernel
end P200.Phase
