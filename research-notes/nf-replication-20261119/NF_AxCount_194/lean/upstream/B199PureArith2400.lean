module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange2400 : checkRange 2400 12 = true := by decide +kernel
theorem phaseRange2412 : checkRange 2412 12 = true := by decide +kernel
theorem phaseRange2424 : checkRange 2424 12 = true := by decide +kernel
theorem phaseRange2436 : checkRange 2436 12 = true := by decide +kernel
end P199.Phase
