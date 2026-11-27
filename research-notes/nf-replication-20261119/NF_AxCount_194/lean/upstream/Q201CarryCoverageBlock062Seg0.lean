module
public import Q201CarryCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
def carryCasesCoverageSplit62_0 : List Case := [⟨2973, false, 2974, false, 41, 1, 48⟩, ⟨2975, false, 2976, false, 38, 1, 45⟩, ⟨2975, true, 2979, false, 37, 2, 44⟩, ⟨2976, false, 2977, false, 39, 1, 46⟩, ⟨2977, false, 2978, false, 40, 1, 47⟩, ⟨2979, false, 2980, false, 38, 1, 45⟩, ⟨2979, true, 2982, false, 35, 4, 42⟩, ⟨2980, false, 2981, false, 39, 1, 46⟩]
theorem coverCarry62_0 : carryCasesCoverageSplit62_0.map (fun c => key c.pc c.zero) = eligibleCarry 5946 18 := by decide +kernel
end P201.Carry
