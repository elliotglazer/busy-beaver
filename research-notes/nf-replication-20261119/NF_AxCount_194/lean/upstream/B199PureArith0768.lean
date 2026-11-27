module
public import P199ArithmeticPhases
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Phase
theorem phaseRange768 : checkRange 768 12 = true := by decide +kernel
theorem phaseRange780 : checkRange 780 12 = true := by decide +kernel
theorem phaseRange792 : checkRange 792 12 = true := by decide +kernel
theorem phaseRange804 : checkRange 804 12 = true := by decide +kernel
end P199.Phase
