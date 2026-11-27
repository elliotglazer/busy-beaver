module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1008 : checkRange 1008 12 = true := by decide +kernel
theorem phaseRange1020 : checkRange 1020 12 = true := by decide +kernel
theorem phaseRange1032 : checkRange 1032 12 = true := by decide +kernel
theorem phaseRange1044 : checkRange 1044 12 = true := by decide +kernel
end P199.Phase
