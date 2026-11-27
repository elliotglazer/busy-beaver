module
public import Champion.K214.Source.Head5Prefix

@[expose] public section
open M6.Source

#print axioms K214.Source.Program.sites_count
#print axioms K214.Source.Program.resolve_tree
#print axioms K214.Source.head5_push_bound
#print axioms K214.Source.head5_copyH_bound
#print axioms K214.Source.head5_push
#print axioms K214.Source.head5_copyH
#print axioms K214.Source.head5_prefix_plan
#print axioms K214.Source.head5_prefix_steps

example (t a d h l bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 1677 ⟨t, a, d, h, l, stack⟩ bottom frame)
      (AXMacro.configAt 1703 ⟨h, a, d, h, l, t :: stack⟩ bottom frame) :=
  K214.Source.head5_prefix_steps ⟨t, a, d, h, l, stack⟩ bottom frame
