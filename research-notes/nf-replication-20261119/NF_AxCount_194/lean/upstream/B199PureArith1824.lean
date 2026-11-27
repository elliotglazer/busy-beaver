module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange1824 : checkRange 1824 12 = true := by decide +kernel
theorem phaseRange1836 : checkRange 1836 12 = true := by decide +kernel
theorem phaseRange1848 : checkRange 1848 12 = true := by decide +kernel
theorem phaseRange1860 : checkRange 1860 12 = true := by decide +kernel
end P199.Phase
