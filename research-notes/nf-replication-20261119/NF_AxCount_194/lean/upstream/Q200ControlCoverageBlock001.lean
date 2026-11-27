module
public import Q200ControlCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control
theorem coverControl1 : controlCasesPart48.map Case.pc = eligibleControl 150 154 := by decide +kernel

end P200.Control
