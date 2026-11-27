module
public import P201CtrlWitness
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Control
theorem pure_positive : controlCases.all (fun c => decide (0 < c.prefixSteps)) = true := by decide +kernel
end P201.Control
#print axioms P201.Control.pure_positive
