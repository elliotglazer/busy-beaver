module
public import P198MachineSource
public meta import P198MachineSource
public import C198Raw
public meta import C198Raw
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P198.Source
/-- Every raw decoded register command is compared to the total CFG used by the logic proof. -/
private theorem agreement : (List.range siteCount).all (fun i => decide (program i = C198.Raw.program i)) = true := by native_decide
theorem eq_raw (pc : Nat) (h : pc < siteCount) : program pc = C198.Raw.program pc := of_decide_eq_true ((List.all_eq_true.mp agreement) pc (List.mem_range.mpr h))
end P198.Source
#print axioms P198.Source.eq_raw
