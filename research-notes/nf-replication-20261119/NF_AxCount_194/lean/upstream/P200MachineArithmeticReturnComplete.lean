module
public import P200PureArithmeticReturnAll
public import P200MachineArithmeticReturns
public meta import P200MachineArithmeticReturns
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.ArithmeticReturn
open P200.KernelRightShift P200.KernelSelectors
theorem all_returns (i : Nat) (inside : i < 3446)
    (active : Phase.enabled (Source.siteAt i) 0 = true) (selected : Bool) :
    let s := Source.siteAt i
    let w := stageWord s selected
    KernelRightShift.WordRun KernelSelectors.returnState CS200.Table.decoderRoot w w
      (initialHead s selected : Int) (finalHead s selected : Int) (duration s selected) := by
  apply checked_return
  have ok := things_checked active (Pure.all_rows i (by omega) inside)
  cases selected
  · exact ok.2.1
  · exact ok.2.2

#print axioms all_returns

end P200.ArithmeticReturn
