module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange288 : checkRange 288 12 = true := by decide +kernel
theorem phaseRange300 : checkRange 300 12 = true := by decide +kernel
theorem phaseRange312 : checkRange 312 12 = true := by decide +kernel
theorem phaseRange324 : checkRange 324 12 = true := by decide +kernel
end P199.Phase
