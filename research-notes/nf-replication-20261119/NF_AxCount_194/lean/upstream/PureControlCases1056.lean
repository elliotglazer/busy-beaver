module
public import P200CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P200.Control
theorem PureControlCases1056 : controlCasesPart1056.all verified = true := by decide +kernel
end P200.Control
