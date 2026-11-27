module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
theorem coverCarry42 : carryCasesPart2016.map (fun c => key c.pc c.zero) = eligibleCarry 4026 97 := by decide +kernel

end P201.Carry
