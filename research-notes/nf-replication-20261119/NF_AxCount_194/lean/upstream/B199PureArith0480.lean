module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange480 : checkRange 480 12 = true := by decide +kernel
theorem phaseRange492 : checkRange 492 12 = true := by decide +kernel
theorem phaseRange504 : checkRange 504 12 = true := by decide +kernel
theorem phaseRange516 : checkRange 516 12 = true := by decide +kernel
end P199.Phase
