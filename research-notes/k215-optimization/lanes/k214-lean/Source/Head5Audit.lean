module
public import Champion.K214.Source.Head5

@[expose] public section
open M6.Source

#print axioms K214.Source.head5_cons_1779
#print axioms K214.Source.head5_copyH_1825
#print axioms K214.Source.head5_cons_1832
#print axioms K214.Source.head5_cons_1881
#print axioms K214.Source.head5_plan
#print axioms K214.Source.head5_steps

example (t a d h l bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 1677 ⟨t, a, d, h, l, stack⟩ bottom frame)
      (AXMacro.configAt 1908
        ⟨PA196.Logic.wex h (PA196.Logic.weq h d), a, d, h, l, t :: stack⟩ bottom frame) :=
  K214.Source.head5_steps ⟨t, a, d, h, l, stack⟩ bottom frame
