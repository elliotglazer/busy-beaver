module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2208 : checkRange 2208 12 = true := by decide +kernel
theorem phaseRange2220 : checkRange 2220 12 = true := by decide +kernel
theorem phaseRange2232 : checkRange 2232 12 = true := by decide +kernel
theorem phaseRange2244 : checkRange 2244 12 = true := by decide +kernel
end P200.Phase
