module
public import Champion.K214.Source.MPFetch
public import Champion.K214.Source.ShiftCommand
public import M6.Source.Enumeration

/-!
Total one-command refinement for the actual K214 parser and source program.
The result retains the complete command store even when Shift halts.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- The two actual command endpoints, retaining the final four-register store. -/
inductive CommandResult where
  | normal (store : PA196.Commands.Store)
  | halted (store : PA196.Commands.Store)

/-- The literal K214 command operation on every parser command and raw store. -/
def executeCommand : Enumeration.Command → PA196.Commands.Store → CommandResult
  | .shift, s =>
      if s.t+s.h=1 then .halted ⟨s.h,s.w,s.d,0⟩
      else .normal ⟨s.h,(Cantor.decode s.w).2,s.d,(Cantor.decode s.w).1⟩
  | .mp x, s => .normal (mpOutput x s)
  | .ax c x y, s => .normal (K214.Numeric.nativeAxOutput c x y s)

/-- Encode the exact endpoint, including its counter, residual pointer and scratch. -/
def commandResultConfig (n l : Nat) : CommandResult → Configuration
  | .normal s => commandConfig 25 n l 0 s
  | .halted s => ⟨.halted,commandRegisters n l 0 s⟩

/-- The target selected by the actual fresh/positive fetch and total raw parser. -/
def parsedCommandTarget (n l : Nat) (s : PA196.Commands.Store) : Configuration :=
  let p := Enumeration.parse (FetchDispatch.seed n l)
  commandResultConfig (FetchDispatch.nextN n l) p.next (executeCommand p.command s)

theorem commandResultConfig_shift (n l : Nat) (s : PA196.Commands.Store) :
    commandResultConfig n l (executeCommand .shift s) = shiftTarget n l s := by
  by_cases hs : s.t+s.h=1 <;>
    simp only [executeCommand, commandResultConfig, shiftTarget, hs, ↓reduceIte]

/-- Every raw number is exactly the encoding of its parsed command and tail. -/
theorem encode_parsed_command (u : Nat) :
    Enumeration.encodeCommand (Enumeration.parse u).command (Enumeration.parse u).next = u := by
  rcases hp : Cantor.decode u with ⟨selector,tail⟩
  have hu : Cantor.pair selector tail = u := by
    simpa only [hp] using Cantor.pair_decode u
  cases selector with
  | zero =>
    simpa only [Enumeration.parse, hp, Enumeration.encodeCommand] using hu
  | succ selector =>
    cases selector with
    | zero =>
      simpa only [Enumeration.parse, hp, Enumeration.encodeCommand, Cantor.pair_decode] using hu
    | succ c =>
      simpa only [Enumeration.parse, hp, Enumeration.encodeCommand, Cantor.pair_decode] using hu

/-- All three actual branch proofs are consumed at their exact encoded entries. -/
theorem encoded_command_steps (c : Enumeration.Command) (n l tail : Nat)
    (s : PA196.Commands.Store)
    (hseed : FetchDispatch.seed n l = Enumeration.encodeCommand c tail) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (commandResultConfig (FetchDispatch.nextN n l) tail (executeCommand c s)) := by
  cases c with
  | shift =>
    simpa only [commandResultConfig_shift] using shift_command_steps n l tail s hseed
  | mp x =>
    simpa only [executeCommand, commandResultConfig] using mp_command_steps n l x tail s hseed
  | ax c x y =>
    simpa only [executeCommand, commandResultConfig] using ax_command_steps n l c x y tail s hseed

/-- Unconditional total parser refinement, including the exact Shift halt. -/
theorem total_command_steps (n l : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (parsedCommandTarget n l s) := by
  have hseed : FetchDispatch.seed n l =
      Enumeration.encodeCommand (Enumeration.parse (FetchDispatch.seed n l)).command
        (Enumeration.parse (FetchDispatch.seed n l)).next :=
    (encode_parsed_command (FetchDispatch.seed n l)).symm
  simpa only [parsedCommandTarget] using
    encoded_command_steps (Enumeration.parse (FetchDispatch.seed n l)).command n l
      (Enumeration.parse (FetchDispatch.seed n l)).next s hseed

/-- A fresh fetch reads its counter as raw code, then increments that counter. -/
theorem fresh_total_command_steps (raw : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 raw 0 0 s)
      (commandResultConfig (raw+1) (Enumeration.parse raw).next
        (executeCommand (Enumeration.parse raw).command s)) := by
  simpa only [parsedCommandTarget, FetchDispatch.seed, FetchDispatch.nextN, ↓reduceIte] using
    total_command_steps raw 0 s

/-- A positive continuation reads pointer-1 and leaves the counter unchanged. -/
theorem positive_total_command_steps (n raw : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n (raw+1) 0 s)
      (commandResultConfig n (Enumeration.parse raw).next
        (executeCommand (Enumeration.parse raw).command s)) := by
  simpa [parsedCommandTarget, FetchDispatch.seed, FetchDispatch.nextN] using
    total_command_steps n (raw+1) s

/-- The parsed residual strictly decreases every positive continuation pointer. -/
theorem positive_command_pointer_decreases (raw : Nat) :
    (Enumeration.parse raw).next < raw+1 :=
  Nat.lt_succ_of_le (Enumeration.parse_next_le raw)

end K214.Source
