module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2112 : checkRange 2112 12 = true := by decide +kernel
theorem phaseRange2124 : checkRange 2124 12 = true := by decide +kernel
theorem phaseRange2136 : checkRange 2136 12 = true := by decide +kernel
theorem phaseRange2148 : checkRange 2148 12 = true := by decide +kernel
end P200.Phase
