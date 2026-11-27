module
public import Champion.K214.Source.AXRho8

@[expose] public section
open M6.Source

#print axioms K214.Source.ax_rho8_copyA_389
#print axioms K214.Source.ax_rho8_cons_264
#print axioms K214.Source.ax_rho8_cons_476
#print axioms K214.Source.ax_rho8_plan
#print axioms K214.Source.ax_rho8_steps
#print axioms K214.Source.ax_through_rho8_steps

example (t a d h y x tail bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 503
        ⟨PA196.Logic.wim (PA196.Logic.wim (PA196.Logic.wim (h + y) d) (d + x))
          (PA196.Logic.wim (PA196.Logic.wim (d + x) (h + y)) (PA196.Logic.wim a (h + y))),
          a, d + x, h + y, tail, PA196.Logic.wal d h :: t :: stack⟩ bottom frame) :=
  K214.Source.ax_through_rho8_steps t a d h y x tail bottom stack frame
