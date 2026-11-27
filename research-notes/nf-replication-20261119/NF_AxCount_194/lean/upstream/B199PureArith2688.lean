module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange2688 : checkRange 2688 12 = true := by decide +kernel
theorem phaseRange2700 : checkRange 2700 12 = true := by decide +kernel
theorem phaseRange2712 : checkRange 2712 12 = true := by decide +kernel
theorem phaseRange2724 : checkRange 2724 12 = true := by decide +kernel
end P199.Phase
