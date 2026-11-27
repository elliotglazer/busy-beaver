module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange528 : checkRange 528 12 = true := by decide +kernel
theorem phaseRange540 : checkRange 540 12 = true := by decide +kernel
theorem phaseRange552 : checkRange 552 12 = true := by decide +kernel
theorem phaseRange564 : checkRange 564 12 = true := by decide +kernel
end P199.Phase
