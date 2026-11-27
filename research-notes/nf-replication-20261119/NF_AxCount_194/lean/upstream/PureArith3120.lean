module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange3120 : checkRange 3120 12 = true := by decide +kernel
theorem phaseRange3132 : checkRange 3132 12 = true := by decide +kernel
theorem phaseRange3144 : checkRange 3144 12 = true := by decide +kernel
theorem phaseRange3156 : checkRange 3156 12 = true := by decide +kernel
end P200.Phase
