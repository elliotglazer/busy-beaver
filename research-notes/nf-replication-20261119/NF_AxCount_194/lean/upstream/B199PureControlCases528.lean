module
public import P199CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 250000
namespace P199.Control
theorem B199PureControlCases528 : controlCasesPart528.all verified = true := by decide +kernel
end P199.Control
