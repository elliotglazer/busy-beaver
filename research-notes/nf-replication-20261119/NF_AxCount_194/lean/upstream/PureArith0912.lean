module
public import P200ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Phase
theorem phaseRange912 : checkRange 912 12 = true := by decide +kernel
theorem phaseRange924 : checkRange 924 12 = true := by decide +kernel
theorem phaseRange936 : checkRange 936 12 = true := by decide +kernel
theorem phaseRange948 : checkRange 948 12 = true := by decide +kernel
end P200.Phase
