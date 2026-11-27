module
public import Champion.K214.Source.ShiftCommand

@[expose] public section
open M6.Source

#print axioms K214.Source.S36Lift.exact_pre_guard
#print axioms K214.Source.NIPGuard.s36_halts_of_sum_one
#print axioms K214.Source.StackDecode.unpair
#print axioms K214.Source.ShiftCommand.normal_of_sum_ne_one
#print axioms K214.Source.shift_body_steps
#print axioms K214.Source.shift_command_steps

example (n l w d : Nat) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 4351 n l 0 ⟨0, w, d, 1⟩)
      ⟨.halted, K214.Source.commandRegisters n l 0 ⟨1, w, d, 0⟩⟩ :=
  K214.Source.shift_body_steps n l ⟨0, w, d, 1⟩

example (n l w d : Nat) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 4351 n l 0 ⟨1, w, d, 0⟩)
      ⟨.halted, K214.Source.commandRegisters n l 0 ⟨0, w, d, 0⟩⟩ :=
  K214.Source.shift_body_steps n l ⟨1, w, d, 0⟩

example (n l w d : Nat) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 4351 n l 0 ⟨0, w, d, 0⟩)
      (K214.Source.commandConfig 25 n l 0 ⟨0, (Cantor.decode w).2, d, (Cantor.decode w).1⟩) :=
  K214.Source.shift_body_steps n l ⟨0, w, d, 0⟩

example (tail : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps K214.Source.Program.sites m
      (K214.Source.commandConfig 25 (Cantor.pair 0 tail) 0 0 s)
      (K214.Source.shiftTarget (Cantor.pair 0 tail + 1) tail s) :=
  K214.Source.shift_command_steps _ 0 tail s rfl
