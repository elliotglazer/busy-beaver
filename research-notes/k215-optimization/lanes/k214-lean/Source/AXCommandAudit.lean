module
public import Champion.K214.Source.AXCommand

@[expose] public section
open M6.Source

#print axioms K214.Source.Fetch.total
#print axioms K214.Source.Dispatch.total
#print axioms K214.Source.FetchDispatch.total
#print axioms K214.Source.fetch_command_steps
#print axioms K214.Source.ax_body_command_steps
#print axioms K214.Source.ax_command_steps

example (a x y tail : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 25 (Cantor.pair (a + 2) (Cantor.pair y (Cantor.pair x tail))) 0 0 s)
      (K214.Source.commandConfig 25 (Cantor.pair (a + 2) (Cantor.pair y (Cantor.pair x tail)) + 1)
        tail 0 (K214.Numeric.nativeAxOutput a x y s)) :=
  K214.Source.ax_command_steps _ 0 a x y tail s rfl

example (n a x y tail : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 25 n (Cantor.pair (a + 2) (Cantor.pair y (Cantor.pair x tail)) + 1) 0 s)
      (K214.Source.commandConfig 25 n tail 0 (K214.Numeric.nativeAxOutput a x y s)) :=
  K214.Source.ax_command_steps n _ a x y tail s rfl
