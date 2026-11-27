module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange96 : checkRange 96 12 = true := by decide +kernel
theorem phaseRange108 : checkRange 108 12 = true := by decide +kernel
theorem phaseRange120 : checkRange 120 12 = true := by decide +kernel
theorem phaseRange132 : checkRange 132 12 = true := by decide +kernel
end P200.Phase
