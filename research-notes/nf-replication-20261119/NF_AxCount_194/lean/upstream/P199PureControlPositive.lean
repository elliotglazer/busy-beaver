module
public import P199CtrlWitness

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace P199.Control

theorem positive_control_prefix_kernel_checked :
    controlCases.all (fun c => decide (0 < c.prefixSteps)) = true := by decide +kernel

end P199.Control

#print axioms P199.Control.positive_control_prefix_kernel_checked
