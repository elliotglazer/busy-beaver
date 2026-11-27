module
public import P199CtrlWitness
public import Q200ControlCoverage
@[expose] public section
namespace P199.Control
set_option maxHeartbeats 0
set_option maxRecDepth 250000
theorem shared_coverage : controlCases.map Case.pc = (List.range 3446).filter (fun i => isControl (Source.siteAt i)) := by
  exact P200.Control.control_coverage_pure
#print axioms shared_coverage
end P199.Control
