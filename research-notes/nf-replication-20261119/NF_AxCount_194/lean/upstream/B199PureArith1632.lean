module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1632 : checkRange 1632 12 = true := by decide +kernel
theorem phaseRange1644 : checkRange 1644 12 = true := by decide +kernel
theorem phaseRange1656 : checkRange 1656 12 = true := by decide +kernel
theorem phaseRange1668 : checkRange 1668 12 = true := by decide +kernel
end P199.Phase
