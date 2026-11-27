module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry35 : carryCasesPart1680.map (fun c => key c.pc c.zero) = eligibleCarry 3354 98 := by decide +kernel

end P201.Carry
