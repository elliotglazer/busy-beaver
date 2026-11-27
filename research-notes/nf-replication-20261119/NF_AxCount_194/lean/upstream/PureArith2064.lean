module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2064 : checkRange 2064 12 = true := by decide +kernel
theorem phaseRange2076 : checkRange 2076 12 = true := by decide +kernel
theorem phaseRange2088 : checkRange 2088 12 = true := by decide +kernel
theorem phaseRange2100 : checkRange 2100 12 = true := by decide +kernel
end P200.Phase
