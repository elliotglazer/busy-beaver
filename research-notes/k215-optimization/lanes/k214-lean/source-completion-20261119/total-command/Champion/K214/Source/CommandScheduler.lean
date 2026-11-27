module
public import Champion.K214.Source.TotalCommand

/-!
Scheduler-facing consumers of total command refinement. `none` is the exact
Shift halt, while `some` retains the entire next command store.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- The scheduler's partial-result convention, projected from the literal outcome. -/
def commandStep (c : Enumeration.Command) (s : PA196.Commands.Store) :
    Option PA196.Commands.Store :=
  match executeCommand c s with
  | .normal out => some out
  | .halted _ => none

theorem commandStep_some_iff (c : Enumeration.Command) (s out : PA196.Commands.Store) :
    commandStep c s = some out ↔ executeCommand c s = .normal out := by
  cases hr : executeCommand c s <;> simp [commandStep, hr]

/-- No MP or AX branch is represented as a halt or undefined operation. -/
theorem commandStep_none_iff (c : Enumeration.Command) (s : PA196.Commands.Store) :
    commandStep c s = none ↔ c = .shift ∧ s.t+s.h=1 := by
  cases c with
  | shift =>
    by_cases hs : s.t+s.h=1 <;> simp [commandStep, executeCommand, hs]
  | mp x => simp [commandStep, executeCommand]
  | ax c x y => simp [commandStep, executeCommand]

/-- Consume an actual normal outcome of the total parser theorem. -/
theorem normal_command_steps (n l : Nat) (s out : PA196.Commands.Store)
    (hstep : commandStep (Enumeration.parse (FetchDispatch.seed n l)).command s = some out) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      (commandConfig 25 (FetchDispatch.nextN n l)
        (Enumeration.parse (FetchDispatch.seed n l)).next 0 out) := by
  obtain ⟨m,hm,hs⟩ := total_command_steps n l s
  have hr := (commandStep_some_iff _ s out).mp hstep
  refine ⟨m,hm,?_⟩
  simpa only [parsedCommandTarget, hr, commandResultConfig] using hs

/-- Consume a halt result and retain the exact physical final register file. -/
theorem halted_command_steps (n l : Nat) (s : PA196.Commands.Store)
    (hstep : commandStep (Enumeration.parse (FetchDispatch.seed n l)).command s = none) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
      ⟨.halted,commandRegisters (FetchDispatch.nextN n l)
        (Enumeration.parse (FetchDispatch.seed n l)).next 0 ⟨s.h,s.w,s.d,0⟩⟩ := by
  obtain ⟨m,hm,hs⟩ := total_command_steps n l s
  obtain ⟨hc,hguard⟩ := (commandStep_none_iff _ s).mp hstep
  refine ⟨m,hm,?_⟩
  simpa only [parsedCommandTarget, hc, executeCommand, hguard, ↓reduceIte,
    commandResultConfig] using hs

/-- Every boundary has one of the two proved scheduler outcomes, without a supplier. -/
theorem total_command_cases (n l : Nat) (s : PA196.Commands.Store) :
    (∃ out, commandStep (Enumeration.parse (FetchDispatch.seed n l)).command s = some out ∧
      ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
        (commandConfig 25 (FetchDispatch.nextN n l)
          (Enumeration.parse (FetchDispatch.seed n l)).next 0 out)) ∨
    (commandStep (Enumeration.parse (FetchDispatch.seed n l)).command s = none ∧
      ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 n l 0 s)
        ⟨.halted,commandRegisters (FetchDispatch.nextN n l)
          (Enumeration.parse (FetchDispatch.seed n l)).next 0 ⟨s.h,s.w,s.d,0⟩⟩) := by
  cases hs : commandStep (Enumeration.parse (FetchDispatch.seed n l)).command s with
  | none => exact Or.inr ⟨rfl,halted_command_steps n l s hs⟩
  | some out => exact Or.inl ⟨out,rfl,normal_command_steps n l s out hs⟩

end K214.Source
