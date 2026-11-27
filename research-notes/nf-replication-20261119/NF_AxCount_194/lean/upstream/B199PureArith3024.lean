module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange3024 : checkRange 3024 12 = true := by decide +kernel
theorem phaseRange3036 : checkRange 3036 12 = true := by decide +kernel
theorem phaseRange3048 : checkRange 3048 12 = true := by decide +kernel
theorem phaseRange3060 : checkRange 3060 12 = true := by decide +kernel
end P199.Phase
