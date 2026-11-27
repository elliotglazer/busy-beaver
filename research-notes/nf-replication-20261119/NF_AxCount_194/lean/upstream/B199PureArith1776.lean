module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1776 : checkRange 1776 12 = true := by decide +kernel
theorem phaseRange1788 : checkRange 1788 12 = true := by decide +kernel
theorem phaseRange1800 : checkRange 1800 12 = true := by decide +kernel
theorem phaseRange1812 : checkRange 1812 12 = true := by decide +kernel
end P199.Phase
