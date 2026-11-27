module
public import Champion.K214.Source.CommandWords

/-! Exact execution of a finite positive-pointer residual, retaining an early halt. -/

@[expose] public section
namespace K214.Source
open M6.Source

inductive ResidualResult where
  | normal (store : PA196.Commands.Store)
  | halted (pointer : Nat) (store : PA196.Commands.Store)

/-- Exhaust pointer zero without fetching; a positive pointer reads pointer minus one. -/
def executeResidual : Nat → PA196.Commands.Store → ResidualResult
  | 0, s => .normal s
  | raw+1, s =>
      let p := Enumeration.parse raw
      match executeCommand p.command s with
      | .normal out => executeResidual p.next out
      | .halted out => .halted p.next out
termination_by pointer _ => pointer
decreasing_by exact positive_command_pointer_decreases raw

def residualResultConfig (n : Nat) : ResidualResult → Configuration
  | .normal out => commandConfig 25 n 0 0 out
  | .halted pointer out => ⟨.halted,commandRegisters n pointer 0 out⟩

/-- The actual unconsumed word corresponding to a residual pointer result. -/
def residualWordResult : ResidualResult → WordResult
  | .normal out => .normal out
  | .halted pointer out => .halted (Enumeration.residual pointer) out

/-- The pointer recursion executes exactly the existing enumeration residual. -/
theorem executeResidual_word (pointer : Nat) (s : PA196.Commands.Store) :
    executeWord (Enumeration.residual pointer) s =
      residualWordResult (executeResidual pointer s) := by
  induction pointer using Nat.strongRecOn generalizing s with
  | ind pointer ih =>
    cases pointer with
    | zero => simp only [Enumeration.residual, executeWord, executeResidual, residualWordResult]
    | succ raw =>
      cases hc : executeCommand (Enumeration.parse raw).command s with
      | normal out =>
        simpa only [Enumeration.residual, executeWord, executeResidual, hc] using
          ih (Enumeration.parse raw).next (positive_command_pointer_decreases raw) out
      | halted out =>
        simp only [Enumeration.residual, executeWord, executeResidual, hc, residualWordResult]

/-- Normal completion is exactly exhaustion of the actual residual word. -/
theorem executeResidual_normal_iff (pointer : Nat) (s out : PA196.Commands.Store) :
    executeResidual pointer s = .normal out ↔
      executeWord (Enumeration.residual pointer) s = .normal out := by
  rw [executeResidual_word]
  cases executeResidual pointer s <;> simp [residualWordResult]

/-- Exhaustion gives port 25 at pointer zero; an early halt retains its exact pointer. -/
theorem residual_steps (n pointer : Nat) (s : PA196.Commands.Store) :
    ∃ m, (0 < pointer → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n pointer 0 s)
        (residualResultConfig n (executeResidual pointer s)) := by
  induction pointer using Nat.strongRecOn generalizing s with
  | ind pointer ih =>
    cases pointer with
    | zero =>
      refine ⟨0,by omega,?_⟩
      simpa only [executeResidual, residualResultConfig] using
        (Steps.refl (commandConfig 25 n 0 0 s) :
          Steps Program.sites 0 (commandConfig 25 n 0 0 s) (commandConfig 25 n 0 0 s))
    | succ raw =>
      obtain ⟨m,hm,hs⟩ := positive_total_command_steps n raw s
      cases hc : executeCommand (Enumeration.parse raw).command s with
      | normal out =>
        have hs' : Steps Program.sites m (commandConfig 25 n (raw+1) 0 s)
            (commandConfig 25 n (Enumeration.parse raw).next 0 out) := by
          simpa only [hc, commandResultConfig] using hs
        obtain ⟨k,hk,ht⟩ :=
          ih (Enumeration.parse raw).next (positive_command_pointer_decreases raw) out
        refine ⟨m+k,by omega,?_⟩
        simpa only [executeResidual, hc] using hs'.append ht
      | halted out =>
        refine ⟨m,by omega,?_⟩
        simpa only [executeResidual, hc, commandResultConfig, residualResultConfig] using hs

theorem residual_normal_steps (n pointer : Nat) (s out : PA196.Commands.Store)
    (h : executeResidual pointer s = .normal out) :
    ∃ m, (0 < pointer → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n pointer 0 s) (commandConfig 25 n 0 0 out) := by
  simpa only [h, residualResultConfig] using residual_steps n pointer s

theorem residual_halted_steps (n pointer tail : Nat) (s out : PA196.Commands.Store)
    (h : executeResidual pointer s = .halted tail out) :
    ∃ m, (0 < pointer → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n pointer 0 s)
        ⟨.halted,commandRegisters n tail 0 out⟩ := by
  simpa only [h, residualResultConfig] using residual_steps n pointer s

/-- No command follows the witnessed first halt in the actual residual word. -/
theorem residual_halt_witness (pointer tail : Nat) (s out : PA196.Commands.Store)
    (h : executeResidual pointer s = .halted tail out) :
    ∃ before prefix, Enumeration.residual pointer = prefix ++ .shift :: Enumeration.residual tail ∧
      executeWord prefix s = .normal before ∧ before.t+before.h=1 ∧
      out = ⟨before.h,before.w,before.d,0⟩ := by
  have hw : executeWord (Enumeration.residual pointer) s =
      .halted (Enumeration.residual tail) out := by
    simpa only [h, residualWordResult] using executeResidual_word pointer s
  exact executeWord_halt_witness _ _ s out hw

/-- Even the tail retained by an early halt lies below its incoming positive pointer. -/
theorem residual_halt_pointer_lt (pointer tail : Nat) (s out : PA196.Commands.Store)
    (h : executeResidual pointer s = .halted tail out) : tail < pointer := by
  induction pointer using Nat.strongRecOn generalizing s with
  | ind pointer ih =>
    cases pointer with
    | zero => simp [executeResidual] at h
    | succ raw =>
      cases hc : executeCommand (Enumeration.parse raw).command s with
      | normal after =>
        have hr : executeResidual (Enumeration.parse raw).next after = .halted tail out := by
          simpa only [executeResidual, hc] using h
        exact Nat.lt_trans
          (ih (Enumeration.parse raw).next (positive_command_pointer_decreases raw) after hr)
          (positive_command_pointer_decreases raw)
      | halted after =>
        have he : (Enumeration.parse raw).next = tail ∧ after = out := by
          simpa only [executeResidual, hc, ResidualResult.halted.injEq] using h
        rw [← he.1]
        exact positive_command_pointer_decreases raw

end K214.Source
