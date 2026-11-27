module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange672 : checkRange 672 12 = true := by decide +kernel
theorem phaseRange684 : checkRange 684 12 = true := by decide +kernel
theorem phaseRange696 : checkRange 696 12 = true := by decide +kernel
theorem phaseRange708 : checkRange 708 12 = true := by decide +kernel
end P199.Phase
