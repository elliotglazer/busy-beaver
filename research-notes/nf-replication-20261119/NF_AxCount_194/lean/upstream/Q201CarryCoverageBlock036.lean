module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry36 : carryCasesPart1728.map (fun c => key c.pc c.zero) = eligibleCarry 3452 94 := by decide +kernel

end P201.Carry
