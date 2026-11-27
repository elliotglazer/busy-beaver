module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange144 : checkRange 144 12 = true := by decide +kernel
theorem phaseRange156 : checkRange 156 12 = true := by decide +kernel
theorem phaseRange168 : checkRange 168 12 = true := by decide +kernel
theorem phaseRange180 : checkRange 180 12 = true := by decide +kernel
end P199.Phase
