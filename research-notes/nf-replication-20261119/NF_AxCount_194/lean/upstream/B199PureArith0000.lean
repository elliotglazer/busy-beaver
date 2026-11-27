module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange0 : checkRange 0 12 = true := by decide +kernel
theorem phaseRange12 : checkRange 12 12 = true := by decide +kernel
theorem phaseRange24 : checkRange 24 12 = true := by decide +kernel
theorem phaseRange36 : checkRange 36 12 = true := by decide +kernel
end P199.Phase
