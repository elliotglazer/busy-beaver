module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1920 : checkRange 1920 12 = true := by decide +kernel
theorem phaseRange1932 : checkRange 1932 12 = true := by decide +kernel
theorem phaseRange1944 : checkRange 1944 12 = true := by decide +kernel
theorem phaseRange1956 : checkRange 1956 12 = true := by decide +kernel
end P199.Phase
