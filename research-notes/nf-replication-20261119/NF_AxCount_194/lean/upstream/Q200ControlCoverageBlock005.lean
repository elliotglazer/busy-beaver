module
public import Q200ControlCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control
theorem coverControl5 : controlCasesPart240.map Case.pc = eligibleControl 771 153 := by decide +kernel

end P200.Control
