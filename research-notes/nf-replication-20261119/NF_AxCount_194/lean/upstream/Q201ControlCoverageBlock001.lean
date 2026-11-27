module
public import Q201ControlCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Control
theorem coverControl1 : controlCasesPart48.map Case.pc = eligibleControl 150 154 := by decide +kernel

end P201.Control
