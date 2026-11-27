module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange864 : checkRange 864 12 = true := by decide +kernel
theorem phaseRange876 : checkRange 876 12 = true := by decide +kernel
theorem phaseRange888 : checkRange 888 12 = true := by decide +kernel
theorem phaseRange900 : checkRange 900 12 = true := by decide +kernel
end P199.Phase
