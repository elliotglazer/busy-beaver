module
public import Champion.K214.Source.AXComplete

@[expose] public section
open M6.Source

#print axioms K214.Source.ax_gate_plan
#print axioms K214.Source.ax_gate_code_steps
#print axioms K214.Source.AXCollision.gate
#print axioms K214.Source.ax_collision_steps
#print axioms K214.Source.ax_full_steps
#print axioms K214.Source.ax_return_steps

example (t a d h y x tail bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, 0 < n ∧ Steps K214.Source.Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 25
        ⟨if a = h + y ∨ a = d + x then 0 else K214.Numeric.gateCode (h + y) (d + x) a,
          0, 0, 0, tail,
          [PA196.Logic.head6 (d + x) a (h + y),
           PA196.Logic.wex (h + y) (PA196.Logic.weq (h + y) (d + x)),
           PA196.Logic.head4 (h + y) (d + x) a,
           PA196.Logic.head3 (h + y) (d + x) a,
           PA196.Logic.head2 (d + x) a (h + y), PA196.Logic.head1 (d + x) (h + y),
           PA196.Logic.rho8 (d + x) a (h + y) d, PA196.Logic.wal d h] ++ t :: stack⟩ bottom frame) :=
  K214.Source.ax_return_steps t a d h y x tail bottom stack frame
