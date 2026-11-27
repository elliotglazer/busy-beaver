module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3264 : checkRange 3264 12 = true := by decide +kernel
theorem phaseRange3276 : checkRange 3276 12 = true := by decide +kernel
theorem phaseRange3288 : checkRange 3288 12 = true := by decide +kernel
theorem phaseRange3300 : checkRange 3300 12 = true := by decide +kernel
end P199.Phase
