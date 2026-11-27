module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange336 : checkRange 336 12 = true := by decide +kernel
theorem phaseRange348 : checkRange 348 12 = true := by decide +kernel
theorem phaseRange360 : checkRange 360 12 = true := by decide +kernel
theorem phaseRange372 : checkRange 372 12 = true := by decide +kernel
end P199.Phase
