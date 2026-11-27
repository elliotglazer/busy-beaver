module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1200 : checkRange 1200 12 = true := by decide +kernel
theorem phaseRange1212 : checkRange 1212 12 = true := by decide +kernel
theorem phaseRange1224 : checkRange 1224 12 = true := by decide +kernel
theorem phaseRange1236 : checkRange 1236 12 = true := by decide +kernel
end P200.Phase
