module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry48 : carryCasesPart2304.map (fun c => key c.pc c.zero) = eligibleCarry 4604 96 := by decide +kernel

end P201.Carry
