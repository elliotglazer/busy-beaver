module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3360 : checkRange 3360 12 = true := by decide +kernel
theorem phaseRange3372 : checkRange 3372 12 = true := by decide +kernel
theorem phaseRange3384 : checkRange 3384 12 = true := by decide +kernel
theorem phaseRange3396 : checkRange 3396 12 = true := by decide +kernel
end P199.Phase
