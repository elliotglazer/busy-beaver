module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange720 : checkRange 720 12 = true := by decide +kernel
theorem phaseRange732 : checkRange 732 12 = true := by decide +kernel
theorem phaseRange744 : checkRange 744 12 = true := by decide +kernel
theorem phaseRange756 : checkRange 756 12 = true := by decide +kernel
end P200.Phase
