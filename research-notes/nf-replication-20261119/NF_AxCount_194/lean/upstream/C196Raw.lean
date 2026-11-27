module
public import C196Literal
public import MachineCountdown
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace C196.Raw
open NF192 NF192.Source

def asCommand : NF192.Emitter.Instruction → Command
  | .inc r next => .inc r.val next
  | .dec r z next => .dec r.val z next false
  | .decHalt r next => .dec r.val 3429 next true
  | .jump next => .jump next
  | .halt => .inc 9 0

def program (pc : Nat) : Command := asCommand (C196.Literal.program pc)
def step : Config → Config
  | some (pc,rs) => execute (program pc) rs
  | none => none

def advance : Nat → Config → Config
  | 0, s => s
  | n+1, s => advance n (step s)

theorem advance_add (i j : Nat) (s : Config) :
    advance (i+j) s = advance j (advance i s) := by
  induction i generalizing s with
  | zero => simp [advance]
  | succ i ih => simp only [Nat.succ_add, advance, ih]
theorem countdown_row_3423 : program 3423 = Command.dec 5 3427 3424 false := by decide
theorem countdown_row_3424 : program 3424 = Command.dec 5 3427 3425 false := by decide
theorem countdown_row_3425 : program 3425 = Command.dec 5 3427 3426 false := by decide
theorem countdown_row_3426 : program 3426 = Command.dec 5 3429 3427 true := by decide
theorem countdown_row_3427 : program 3427 = Command.dec 5 3429 3428 false := by decide
theorem countdown_row_3428 : program 3428 = Command.jump 3427 := by decide

private theorem dec_pos {pc target zero : Nat} {hlt : Bool}
    (instruction : program pc = Command.dec 5 zero target hlt) (n : Nat) (rs : Registers) :
    step (goalConfig pc (n+1) rs) = goalConfig target n rs := by
  simp [step, goalConfig, execute, instruction]

private theorem dec_zero {pc target pos : Nat}
    (instruction : program pc = Command.dec 5 target pos false) (rs : Registers) :
    step (goalConfig pc 0 rs) = goalConfig target 0 rs := by
  simp [step, goalConfig, execute, instruction]

private theorem dec_stop {pc zero pos : Nat}
    (instruction : program pc = Command.dec 5 zero pos true) (rs : Registers) :
    step (goalConfig pc 0 rs) = Config.halted := by
  simp [step, goalConfig, execute, instruction]

private theorem jump_step {pc target : Nat} (instruction : program pc = Command.jump target)
    (n : Nat) (rs : Registers) :
    step (goalConfig pc n rs) = goalConfig target n rs := by
  simp [step, goalConfig, execute, instruction]

/-- Every iteration of the clear loop consumes one unit in exactly two steps. -/
theorem clear_all (n : Nat) (rs : Registers) :
    advance (2*n+1) (goalConfig 3427 n rs) = goalConfig 3429 0 rs := by
  induction n with
  | zero =>
    exact dec_zero countdown_row_3427 rs
  | succ k ih =>
    have ticks : 2*(k+1)+1 = 2 + (2*k+1) := by omega
    rw [ticks, advance_add]
    have iteration : advance 2 (goalConfig 3427 (k+1) rs) = goalConfig 3427 k rs := by
      change step (step (goalConfig 3427 (k+1) rs)) = goalConfig 3427 k rs
      rw [dec_pos countdown_row_3427, jump_step countdown_row_3428]
    rw [iteration]
    exact ih

theorem countdown_correct (n : Nat) (rs : Registers) :
    advance (countdownDuration n) (goalConfig 3423 n rs) =
    (if n = 3 then Config.halted else goalConfig 3429 0 rs) := by
  cases n with
  | zero =>
    change step (step (goalConfig 3423 0 rs)) = goalConfig 3429 0 rs
    rw [dec_zero countdown_row_3423, dec_zero countdown_row_3427]
  | succ n =>
    cases n with
    | zero =>
      change step (step (step (goalConfig 3423 1 rs))) = goalConfig 3429 0 rs
      rw [dec_pos countdown_row_3423, dec_zero countdown_row_3424, dec_zero countdown_row_3427]
    | succ n =>
      cases n with
      | zero =>
        change step (step (step (step (goalConfig 3423 2 rs)))) = goalConfig 3429 0 rs
        rw [dec_pos countdown_row_3423, dec_pos countdown_row_3424,
          dec_zero countdown_row_3425, dec_zero countdown_row_3427]
      | succ n =>
        cases n with
        | zero =>
          change step (step (step (step (goalConfig 3423 3 rs)))) = Config.halted
          rw [dec_pos countdown_row_3423, dec_pos countdown_row_3424,
            dec_pos countdown_row_3425, dec_stop countdown_row_3426]
        | succ k =>
          have neq : k.succ.succ.succ.succ ≠ 3 := by omega
          rw [ite_eq_right neq]
          change advance (4+(2*k+1)) (goalConfig 3423 (k+4) rs) = goalConfig 3429 0 rs
          rw [advance_add 4 (2*k+1)]
          have first : advance 4 (goalConfig 3423 (k+4) rs) = goalConfig 3427 k rs := by
            change step (step (step (step (goalConfig 3423 (k+4) rs)))) = goalConfig 3427 k rs
            rw [dec_pos countdown_row_3423, dec_pos countdown_row_3424,
              dec_pos countdown_row_3425, dec_pos countdown_row_3426]
          rw [first, clear_all]

theorem countdown_halts_iff (n : Nat) (rs : Registers) :
    advance (countdownDuration n) (goalConfig 3423 n rs) = Config.halted ↔ n = 3 := by
  rw [countdown_correct]
  by_cases h : n = 3 <;> simp [h, goalConfig]


end C196.Raw
#print axioms C196.Raw.countdown_correct
