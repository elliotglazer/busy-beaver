module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange96 : checkRange 96 12 = true := by decide +kernel
theorem phaseRange108 : checkRange 108 12 = true := by decide +kernel
theorem phaseRange120 : checkRange 120 12 = true := by decide +kernel
theorem phaseRange132 : checkRange 132 12 = true := by decide +kernel
end P199.Phase
