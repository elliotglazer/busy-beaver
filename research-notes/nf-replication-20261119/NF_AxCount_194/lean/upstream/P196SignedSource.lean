module
public import P196MachineSource
public meta import P196MachineSource
public import C196Raw
public meta import C196Raw
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P196.Source
/-- Every raw decoded register command is compared to the total CFG used by the logic proof. -/
private theorem agreement : (List.range siteCount).all (fun i => decide (program i = C196.Raw.program i)) = true := by native_decide
theorem eq_raw (pc : Nat) (h : pc < siteCount) : program pc = C196.Raw.program pc := of_decide_eq_true ((List.all_eq_true.mp agreement) pc (List.mem_range.mpr h))
end P196.Source
#print axioms P196.Source.eq_raw
