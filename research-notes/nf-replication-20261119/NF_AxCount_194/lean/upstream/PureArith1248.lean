module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1248 : checkRange 1248 12 = true := by decide +kernel
theorem phaseRange1260 : checkRange 1260 12 = true := by decide +kernel
theorem phaseRange1272 : checkRange 1272 12 = true := by decide +kernel
theorem phaseRange1284 : checkRange 1284 12 = true := by decide +kernel
end P200.Phase
