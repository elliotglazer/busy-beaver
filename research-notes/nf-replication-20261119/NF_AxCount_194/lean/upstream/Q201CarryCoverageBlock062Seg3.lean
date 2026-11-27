module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_3 : List Case := [⟨2998, false, 2999, false, 42, 1, 49⟩, ⟨2998, true, 3001, false, 38, 5, 45⟩, ⟨2999, false, 3000, false, 43, 1, 50⟩, ⟨3001, false, 3002, false, 39, 1, 46⟩, ⟨3001, true, 3005, false, 37, 3, 44⟩, ⟨3002, false, 3003, false, 40, 1, 47⟩, ⟨3003, false, 3004, false, 41, 1, 48⟩, ⟨3005, false, 3006, false, 38, 1, 45⟩]
theorem coverCarry62_3 : carryCasesCoverageSplit62_3.map (fun c => key c.pc c.zero) = eligibleCarry 5996 15 := by decide +kernel
end P201.Carry
