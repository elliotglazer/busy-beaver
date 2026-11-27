module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_5 : List Case := [⟨3012, true, 3015, false, 41, 4, 48⟩, ⟨3013, false, 3014, false, 45, 1, 52⟩, ⟨3016, false, 3017, false, 40, 1, 47⟩, ⟨3016, true, 3019, false, 38, 3, 45⟩, ⟨3017, false, 3018, false, 41, 1, 48⟩, ⟨3019, false, 3020, false, 41, 1, 48⟩, ⟨3019, true, 3023, false, 40, 2, 47⟩, ⟨3020, false, 3021, false, 42, 1, 49⟩]
theorem coverCarry62_5 : carryCasesCoverageSplit62_5.map (fun c => key c.pc c.zero) = eligibleCarry 6025 17 := by decide +kernel
end P201.Carry
