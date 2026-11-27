module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry22 : carryCasesPart1056.map (fun c => key c.pc c.zero) = eligibleCarry 2108 93 := by decide +kernel

end P201.Carry
