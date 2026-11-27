module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry60 : carryCasesPart2880.map (fun c => key c.pc c.zero) = eligibleCarry 5756 96 := by decide +kernel

end P201.Carry
