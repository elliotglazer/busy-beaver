module
public import P200CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Control
theorem PureControlCases432 : controlCasesPart432.all verified = true := by decide +kernel
end P200.Control
