module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3072 : checkRange 3072 12 = true := by decide +kernel
theorem phaseRange3084 : checkRange 3084 12 = true := by decide +kernel
theorem phaseRange3096 : checkRange 3096 12 = true := by decide +kernel
theorem phaseRange3108 : checkRange 3108 12 = true := by decide +kernel
end P199.Phase
