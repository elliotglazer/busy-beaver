module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1296 : checkRange 1296 12 = true := by decide +kernel
theorem phaseRange1308 : checkRange 1308 12 = true := by decide +kernel
theorem phaseRange1320 : checkRange 1320 12 = true := by decide +kernel
theorem phaseRange1332 : checkRange 1332 12 = true := by decide +kernel
end P199.Phase
