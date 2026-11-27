module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2352 : checkRange 2352 12 = true := by decide +kernel
theorem phaseRange2364 : checkRange 2364 12 = true := by decide +kernel
theorem phaseRange2376 : checkRange 2376 12 = true := by decide +kernel
theorem phaseRange2388 : checkRange 2388 12 = true := by decide +kernel
end P200.Phase
