module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_2 : List Case := [⟨2989, false, 2990, false, 44, 1, 51⟩, ⟨2990, false, 2991, false, 45, 1, 52⟩, ⟨2992, false, 2993, false, 43, 1, 50⟩, ⟨2992, true, 2998, false, 41, 3, 48⟩, ⟨2993, false, 2994, false, 45, 1, 52⟩, ⟨2994, false, 2995, false, 46, 1, 53⟩, ⟨2994, true, 2997, false, 44, 3, 51⟩, ⟨2995, false, 2996, false, 47, 1, 54⟩]
theorem coverCarry62_2 : carryCasesCoverageSplit62_2.map (fun c => key c.pc c.zero) = eligibleCarry 5978 18 := by decide +kernel
end P201.Carry
