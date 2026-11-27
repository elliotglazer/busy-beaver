module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange2640 : checkRange 2640 12 = true := by decide +kernel
theorem phaseRange2652 : checkRange 2652 12 = true := by decide +kernel
theorem phaseRange2664 : checkRange 2664 12 = true := by decide +kernel
theorem phaseRange2676 : checkRange 2676 12 = true := by decide +kernel
end P200.Phase
