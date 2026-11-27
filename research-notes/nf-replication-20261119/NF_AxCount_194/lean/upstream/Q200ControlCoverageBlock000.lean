module
public import Q200ControlCoverageBase
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Control
theorem coverControl0 : controlCasesPart0.map Case.pc = eligibleControl 0 150 := by decide +kernel

end P200.Control
