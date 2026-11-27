module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_4 : List Case := [⟨3005, true, 3008, false, 36, 3, 43⟩, ⟨3006, false, 3007, false, 39, 1, 46⟩, ⟨3008, false, 3009, false, 40, 1, 47⟩, ⟨3008, true, 3016, false, 39, 2, 46⟩, ⟨3009, false, 3010, false, 42, 1, 49⟩, ⟨3010, false, 3011, false, 44, 1, 51⟩, ⟨3010, true, 3012, false, 43, 2, 50⟩, ⟨3012, false, 3013, false, 44, 1, 51⟩]
theorem coverCarry62_4 : carryCasesCoverageSplit62_4.map (fun c => key c.pc c.zero) = eligibleCarry 6011 14 := by decide +kernel
end P201.Carry
