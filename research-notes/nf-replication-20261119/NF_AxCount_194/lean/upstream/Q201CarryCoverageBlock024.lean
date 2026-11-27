module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry24 : carryCasesPart1152.map (fun c => key c.pc c.zero) = eligibleCarry 2300 96 := by decide +kernel

end P201.Carry
