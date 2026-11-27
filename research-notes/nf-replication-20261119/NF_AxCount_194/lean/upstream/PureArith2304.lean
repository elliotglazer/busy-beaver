module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2304 : checkRange 2304 12 = true := by decide +kernel
theorem phaseRange2316 : checkRange 2316 12 = true := by decide +kernel
theorem phaseRange2328 : checkRange 2328 12 = true := by decide +kernel
theorem phaseRange2340 : checkRange 2340 12 = true := by decide +kernel
end P200.Phase
