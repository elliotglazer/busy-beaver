module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1104 : checkRange 1104 12 = true := by decide +kernel
theorem phaseRange1116 : checkRange 1116 12 = true := by decide +kernel
theorem phaseRange1128 : checkRange 1128 12 = true := by decide +kernel
theorem phaseRange1140 : checkRange 1140 12 = true := by decide +kernel
end P200.Phase
