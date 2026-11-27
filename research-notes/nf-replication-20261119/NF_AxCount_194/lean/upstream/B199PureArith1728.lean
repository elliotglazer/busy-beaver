module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1728 : checkRange 1728 12 = true := by decide +kernel
theorem phaseRange1740 : checkRange 1740 12 = true := by decide +kernel
theorem phaseRange1752 : checkRange 1752 12 = true := by decide +kernel
theorem phaseRange1764 : checkRange 1764 12 = true := by decide +kernel
end P199.Phase
