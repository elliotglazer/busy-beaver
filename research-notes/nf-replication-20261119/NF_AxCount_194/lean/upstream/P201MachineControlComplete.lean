module
public import P201CtrlWitness
public meta import P201CtrlWitness
public import Q201ControlCoverage
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Control
theorem cases_verified : controlCases.all verified = true := by native_decide
theorem coverage : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := control_coverage_pure
end P201.Control
