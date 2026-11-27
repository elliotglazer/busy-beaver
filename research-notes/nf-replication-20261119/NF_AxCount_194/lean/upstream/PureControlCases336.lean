module
public import P200CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Control
theorem PureControlCases336 : controlCasesPart336.all verified = true := by decide +kernel
end P200.Control
