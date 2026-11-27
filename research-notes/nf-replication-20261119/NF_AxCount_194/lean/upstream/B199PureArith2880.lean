module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange2880 : checkRange 2880 12 = true := by decide +kernel
theorem phaseRange2892 : checkRange 2892 12 = true := by decide +kernel
theorem phaseRange2904 : checkRange 2904 12 = true := by decide +kernel
theorem phaseRange2916 : checkRange 2916 12 = true := by decide +kernel
end P199.Phase
