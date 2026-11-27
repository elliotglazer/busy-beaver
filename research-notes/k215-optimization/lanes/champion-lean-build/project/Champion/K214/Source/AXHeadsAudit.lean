module
public import Champion.K214.Source.AXHeads

@[expose] public section
open M6.Source

#print axioms K214.Source.ax_head1_steps
#print axioms K214.Source.ax_head2_steps
#print axioms K214.Source.ax_head3_steps
#print axioms K214.Source.ax_head4_steps
#print axioms K214.Source.ax_head6_steps
#print axioms K214.Source.ax_heads_steps

example (t a d h y x tail bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps K214.Source.Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 2258
        ⟨PA196.Logic.head6 (d + x) a (h + y), a, d + x, h + y, tail,
          PA196.Logic.wex (h + y) (PA196.Logic.weq (h + y) (d + x)) ::
          PA196.Logic.head4 (h + y) (d + x) a ::
          PA196.Logic.head3 (h + y) (d + x) a ::
          PA196.Logic.head2 (d + x) a (h + y) ::
          PA196.Logic.head1 (d + x) (h + y) ::
          PA196.Logic.rho8 (d + x) a (h + y) d ::
          PA196.Logic.wal d h :: t :: stack⟩ bottom frame) :=
  K214.Source.ax_heads_steps t a d h y x tail bottom stack frame
