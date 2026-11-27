module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1680 : checkRange 1680 12 = true := by decide +kernel
theorem phaseRange1692 : checkRange 1692 12 = true := by decide +kernel
theorem phaseRange1704 : checkRange 1704 12 = true := by decide +kernel
theorem phaseRange1716 : checkRange 1716 12 = true := by decide +kernel
end P199.Phase
