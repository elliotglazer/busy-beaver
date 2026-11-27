module
public import P194MachineSource
public meta import P194MachineSource
public import C195Raw
public meta import C195Raw
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P194.Source
/-- Every raw decoded register command is compared to the total CFG used by the logic proof. -/
private theorem agreement : (List.range siteCount).all (fun i => decide (program i = C195.Raw.program i)) = true := by native_decide
theorem eq_raw (pc : Nat) (h : pc < siteCount) : program pc = C195.Raw.program pc := of_decide_eq_true ((List.all_eq_true.mp agreement) pc (List.mem_range.mpr h))
end P194.Source
#print axioms P194.Source.eq_raw
