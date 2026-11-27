module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange3216 : checkRange 3216 12 = true := by decide +kernel
theorem phaseRange3228 : checkRange 3228 12 = true := by decide +kernel
theorem phaseRange3240 : checkRange 3240 12 = true := by decide +kernel
theorem phaseRange3252 : checkRange 3252 12 = true := by decide +kernel
end P200.Phase
