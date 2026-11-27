module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_1 : List Case := [⟨2982, false, 2983, false, 40, 1, 47⟩, ⟨2982, true, 2985, false, 39, 2, 46⟩, ⟨2983, false, 2984, false, 41, 1, 48⟩, ⟨2985, false, 2986, false, 41, 1, 48⟩, ⟨2985, true, 2988, false, 40, 2, 47⟩, ⟨2986, false, 2987, false, 42, 1, 49⟩, ⟨2988, false, 2989, false, 43, 1, 50⟩, ⟨2988, true, 2992, false, 42, 2, 49⟩]
theorem coverCarry62_1 : carryCasesCoverageSplit62_1.map (fun c => key c.pc c.zero) = eligibleCarry 5964 14 := by decide +kernel
end P201.Carry
