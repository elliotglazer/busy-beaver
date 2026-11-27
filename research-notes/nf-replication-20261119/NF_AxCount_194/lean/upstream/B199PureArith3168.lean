module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3168 : checkRange 3168 12 = true := by decide +kernel
theorem phaseRange3180 : checkRange 3180 12 = true := by decide +kernel
theorem phaseRange3192 : checkRange 3192 12 = true := by decide +kernel
theorem phaseRange3204 : checkRange 3204 12 = true := by decide +kernel
end P199.Phase
