module
public import Champion.K214.Source.Head5Equality

@[expose] public section
open M6.Source

#print axioms K214.Source.head5_equality_push_bound
#print axioms K214.Source.head5_equality_copyD_bound
#print axioms K214.Source.head5_equality_unpair_bound
#print axioms K214.Source.head5_equality_pair_bound
#print axioms K214.Source.head5_equality_times4_bound
#print axioms K214.Source.head5_equality_cons
#print axioms K214.Source.head5_equality_plan
#print axioms K214.Source.head5_equality_steps

example (t a d h l bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 1677 ⟨t, a, d, h, l, stack⟩ bottom frame)
      (AXMacro.configAt 1759 ⟨4 * Cantor.pair h d + 3, a, d, h, l, t :: stack⟩ bottom frame) :=
  K214.Source.head5_equality_steps ⟨t, a, d, h, l, stack⟩ bottom frame
