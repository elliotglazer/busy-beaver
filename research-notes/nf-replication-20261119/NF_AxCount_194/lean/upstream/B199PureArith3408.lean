module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3408 : checkRange 3408 12 = true := by decide +kernel
theorem phaseRange3420 : checkRange 3420 12 = true := by decide +kernel
theorem phaseRange3432 : checkRange 3432 12 = true := by decide +kernel
theorem phaseRange3444 : checkRange 3444 2 = true := by decide +kernel
end P199.Phase
