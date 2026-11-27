module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange960 : checkRange 960 12 = true := by decide +kernel
theorem phaseRange972 : checkRange 972 12 = true := by decide +kernel
theorem phaseRange984 : checkRange 984 12 = true := by decide +kernel
theorem phaseRange996 : checkRange 996 12 = true := by decide +kernel
end P199.Phase
