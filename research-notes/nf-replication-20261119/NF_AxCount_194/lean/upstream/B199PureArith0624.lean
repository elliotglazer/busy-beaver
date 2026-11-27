module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange624 : checkRange 624 12 = true := by decide +kernel
theorem phaseRange636 : checkRange 636 12 = true := by decide +kernel
theorem phaseRange648 : checkRange 648 12 = true := by decide +kernel
theorem phaseRange660 : checkRange 660 12 = true := by decide +kernel
end P199.Phase
