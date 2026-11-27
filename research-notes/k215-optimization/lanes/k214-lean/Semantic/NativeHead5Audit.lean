module
public import Champion.K214.Semantic.NativeHead5
public section

#print axioms K214.Numeric.nativeHead5_effect

example (t a d h l : Nat) (stack : List Nat) :
    M6.Source.AXMacro.run K214.Numeric.nativeHead5Program ⟨t,a,d,h,l,stack⟩ =
      some ⟨PA196.Logic.wex h (PA196.Logic.weq h d),a,d,h,l,t::stack⟩ :=
  K214.Numeric.nativeHead5_effect ⟨t,a,d,h,l,stack⟩
