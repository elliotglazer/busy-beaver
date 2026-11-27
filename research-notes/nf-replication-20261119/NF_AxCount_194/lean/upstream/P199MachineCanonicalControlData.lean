module
public import P199MachineCanonicalControlMasks
public import P199PureControlMasks
public import P199PureControlPositive


@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P199.CanonicalControl
open Control Frame
theorem checked (pc : Nat) (hi : pc < 3446) : maskCheck pc = true := mask_all pc hi
theorem data_for (pc : Nat) (hi : pc < 3446) :
    (addressBits pc).length ≤ 44 ∧
    BitsWord.encode (windowWord pc) = pathMask (Source.siteAt pc).address ∧
    (isControl (Source.siteAt pc) = true → Source.destination (targetAddress (Source.siteAt pc)) < 3446) :=
  of_decide_eq_true (checked pc hi)

theorem positive_prefixes : controlCases.all (fun c => decide (0 < c.prefixSteps)) = true := P199.Control.positive_control_prefix_kernel_checked

end P199.CanonicalControl

#print axioms P199.CanonicalControl.checked
#print axioms P199.CanonicalControl.positive_prefixes
