module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1968 : checkRange 1968 12 = true := by decide +kernel
theorem phaseRange1980 : checkRange 1980 12 = true := by decide +kernel
theorem phaseRange1992 : checkRange 1992 12 = true := by decide +kernel
theorem phaseRange2004 : checkRange 2004 12 = true := by decide +kernel
end P199.Phase
