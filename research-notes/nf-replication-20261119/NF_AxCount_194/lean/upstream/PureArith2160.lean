module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2160 : checkRange 2160 12 = true := by decide +kernel
theorem phaseRange2172 : checkRange 2172 12 = true := by decide +kernel
theorem phaseRange2184 : checkRange 2184 12 = true := by decide +kernel
theorem phaseRange2196 : checkRange 2196 12 = true := by decide +kernel
end P200.Phase
