module
public import P199PureArithmeticReturnAll
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn
theorem all_checked (i : Nat) (hi : i < 3446) : check i = true := by
  exact Pure.all_rows i (by omega) hi

theorem all_finite_returns (i : Nat) (hi : i < 3446)
    (active : Phase.enabled (Source.siteAt i) 0 = true) :
    (Source.siteAt i).argument < 9 ∧ Spec (Source.siteAt i) false ∧ Spec (Source.siteAt i) true :=
  things_checked active (all_checked i hi)

#print axioms all_finite_returns
end P199.ArithmeticReturn
