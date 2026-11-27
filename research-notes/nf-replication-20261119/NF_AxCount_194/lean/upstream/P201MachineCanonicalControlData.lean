module
public import P201MachineCanonicalControlMasks
public meta import P201MachineCanonicalControlMasks
public import Q201positive
public import Q201Masks
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.CanonicalControl
open Control Frame
theorem checked (pc : Nat) (hi : pc < 3446) : maskCheck pc = true := mask_all pc hi
theorem data_for (pc : Nat) (hi : pc < 3446) :
    (addressBits pc).length ≤ 39 ∧
    BitsWord.encode (windowWord pc) = pathMask (Source.siteAt pc).address ∧
    (isControl (Source.siteAt pc) = true → Source.destination (targetAddress (Source.siteAt pc)) < 3446) :=
  of_decide_eq_true (checked pc hi)

theorem positive_prefixes : controlCases.all (fun c => decide (0 < c.prefixSteps)) = true := P201.Control.pure_positive

end P201.CanonicalControl
