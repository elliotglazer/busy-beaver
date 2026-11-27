module
public import P200CtrlWitness

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace P200.Control

theorem positive_control_prefix_kernel_checked :
    controlCases.all (fun c => decide (0 < c.prefixSteps)) = true := by decide +kernel

end P200.Control

#print axioms P200.Control.positive_control_prefix_kernel_checked
