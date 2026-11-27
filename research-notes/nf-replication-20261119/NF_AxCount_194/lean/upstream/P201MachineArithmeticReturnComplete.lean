module
public import P201MachineArithmeticReturns
public meta import P201MachineArithmeticReturns
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.ArithmeticReturn
open P201.KernelRightShift P201.KernelSelectors
theorem all_checked (i : Nat) (hi : i < 3446) : check i = true := by
  have checked : checkRange 0 3446 = true := by native_decide
  exact checked_in_range checked (by omega) (by omega)
theorem all_returns (i : Nat) (inside : i < 3446)
    (active : Phase.enabled (Source.siteAt i) 0 = true) (selected : Bool) :
    let s := Source.siteAt i
    let w := stageWord s selected
    KernelRightShift.WordRun KernelSelectors.returnState CS201.Table.decoderRoot w w
      (initialHead s selected : Int) (finalHead s selected : Int) (duration s selected) := by
  apply checked_return
  have ok := things_checked active (all_checked i inside)
  cases selected
  · exact ok.2.1
  · exact ok.2.2

#print axioms all_returns

end P201.ArithmeticReturn
