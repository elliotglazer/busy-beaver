module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange1872 : checkRange 1872 12 = true := by decide +kernel
theorem phaseRange1884 : checkRange 1884 12 = true := by decide +kernel
theorem phaseRange1896 : checkRange 1896 12 = true := by decide +kernel
theorem phaseRange1908 : checkRange 1908 12 = true := by decide +kernel
end P200.Phase
