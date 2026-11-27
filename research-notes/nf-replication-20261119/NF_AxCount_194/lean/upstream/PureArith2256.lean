module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2256 : checkRange 2256 12 = true := by decide +kernel
theorem phaseRange2268 : checkRange 2268 12 = true := by decide +kernel
theorem phaseRange2280 : checkRange 2280 12 = true := by decide +kernel
theorem phaseRange2292 : checkRange 2292 12 = true := by decide +kernel
end P200.Phase
