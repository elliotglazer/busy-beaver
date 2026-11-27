module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange240 : checkRange 240 12 = true := by decide +kernel
theorem phaseRange252 : checkRange 252 12 = true := by decide +kernel
theorem phaseRange264 : checkRange 264 12 = true := by decide +kernel
theorem phaseRange276 : checkRange 276 12 = true := by decide +kernel
end P199.Phase
