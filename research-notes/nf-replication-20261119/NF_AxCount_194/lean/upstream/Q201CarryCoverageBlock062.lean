module
public import Q201CarryCoverageBlock062Seg0
public import Q201CarryCoverageBlock062Seg1
public import Q201CarryCoverageBlock062Seg2
public import Q201CarryCoverageBlock062Seg3
public import Q201CarryCoverageBlock062Seg4
public import Q201CarryCoverageBlock062Seg5
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Carry
private theorem coverCarry62_parts : carryCasesPart2976 = [carryCasesCoverageSplit62_0,carryCasesCoverageSplit62_1,carryCasesCoverageSplit62_2,carryCasesCoverageSplit62_3,carryCasesCoverageSplit62_4,carryCasesCoverageSplit62_5].flatten := rfl
theorem coverCarry62 : carryCasesPart2976.map (fun c => key c.pc c.zero) = eligibleCarry 5946 96 := by
  simp only [coverCarry62_parts,List.flatten_cons,List.flatten_nil,List.map_append,List.map_nil,List.append_nil,coverCarry62_0,coverCarry62_1,coverCarry62_2,coverCarry62_3,coverCarry62_4,coverCarry62_5]
  rw [eligibleCarry_append 6011 14 17]
  rw [eligibleCarry_append 5996 15 31]
  rw [eligibleCarry_append 5978 18 46]
  rw [eligibleCarry_append 5964 14 64]
  exact eligibleCarry_append 5946 18 78

end P201.Carry
