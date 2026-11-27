module
public import Champion.K214.Source.AXPrelude

@[expose] public section
open M6.Source

#print axioms K214.Source.ax_prelude_readH_131_bound
#print axioms K214.Source.ax_prelude_readD_224_bound
#print axioms K214.Source.ax_prelude_readH_131
#print axioms K214.Source.ax_prelude_readD_224
#print axioms K214.Source.ax_prelude_plan
#print axioms K214.Source.ax_prelude_steps

example (t a d h y x tail bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 238
        ⟨4 * Cantor.pair (h + y) d, a, d + x, h + y, tail,
          (4 * Cantor.pair h d + 2) :: t :: stack⟩ bottom frame) :=
  K214.Source.ax_prelude_steps t a d h y x tail bottom stack frame
