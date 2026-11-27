module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange48 : checkRange 48 12 = true := by decide +kernel
theorem phaseRange60 : checkRange 60 12 = true := by decide +kernel
theorem phaseRange72 : checkRange 72 12 = true := by decide +kernel
theorem phaseRange84 : checkRange 84 12 = true := by decide +kernel
end P200.Phase
