module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2016 : checkRange 2016 12 = true := by decide +kernel
theorem phaseRange2028 : checkRange 2028 12 = true := by decide +kernel
theorem phaseRange2040 : checkRange 2040 12 = true := by decide +kernel
theorem phaseRange2052 : checkRange 2052 12 = true := by decide +kernel
end P200.Phase
