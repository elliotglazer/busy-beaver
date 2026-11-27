module
public import Champion.K214.Source.ResidualScheduler

/-! A fresh counter fetch followed by its complete finite residual. -/

@[expose] public section
namespace K214.Source
open M6.Source

/-- A candidate always executes its first parsed command, including raw zero. -/
def executeCandidate (raw : Nat) (s : PA196.Commands.Store) : ResidualResult :=
  let p := Enumeration.parse raw
  match executeCommand p.command s with
  | .normal out => executeResidual p.next out
  | .halted out => .halted p.next out

theorem executeResidual_succ (raw : Nat) (s : PA196.Commands.Store) :
    executeResidual (raw+1) s = executeCandidate raw s := by
  rw [executeResidual, executeCandidate]

/-- Fresh candidate semantics is exactly the existing enumeration word. -/
theorem executeCandidate_word (raw : Nat) (s : PA196.Commands.Store) :
    executeWord (Enumeration.word raw) s = residualWordResult (executeCandidate raw s) := by
  rw [← executeResidual_succ, ← Enumeration.residual_succ]
  exact executeResidual_word (raw+1) s

theorem executeCandidate_normal_iff (raw : Nat) (s out : PA196.Commands.Store) :
    executeCandidate raw s = .normal out ↔
      executeWord (Enumeration.word raw) s = .normal out := by
  rw [executeCandidate_word]
  cases executeCandidate raw s <;> simp [residualWordResult]

/-- Fetch once at pointer zero, then execute the residual with the incremented counter. -/
theorem candidate_steps (raw : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 raw 0 0 s)
      (residualResultConfig (raw+1) (executeCandidate raw s)) := by
  obtain ⟨m,hm,hs⟩ := fresh_total_command_steps raw s
  cases hc : executeCommand (Enumeration.parse raw).command s with
  | normal out =>
    have hs' : Steps Program.sites m (commandConfig 25 raw 0 0 s)
        (commandConfig 25 (raw+1) (Enumeration.parse raw).next 0 out) := by
      simpa only [hc, commandResultConfig] using hs
    obtain ⟨k,hk,ht⟩ := residual_steps (raw+1) (Enumeration.parse raw).next out
    refine ⟨m+k,by omega,?_⟩
    simpa only [executeCandidate, hc] using hs'.append ht
  | halted out =>
    refine ⟨m,hm,?_⟩
    simpa only [executeCandidate, hc, commandResultConfig, residualResultConfig] using hs

theorem candidate_normal_steps (raw : Nat) (s out : PA196.Commands.Store)
    (h : executeCandidate raw s = .normal out) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 raw 0 0 s)
      (commandConfig 25 (raw+1) 0 0 out) := by
  simpa only [h, residualResultConfig] using candidate_steps raw s

theorem candidate_halted_steps (raw tail : Nat) (s out : PA196.Commands.Store)
    (h : executeCandidate raw s = .halted tail out) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 raw 0 0 s)
      ⟨.halted,commandRegisters (raw+1) tail 0 out⟩ := by
  simpa only [h, residualResultConfig] using candidate_steps raw s

theorem candidate_halt_witness (raw tail : Nat) (s out : PA196.Commands.Store)
    (h : executeCandidate raw s = .halted tail out) :
    ∃ before prefix, Enumeration.word raw = prefix ++ .shift :: Enumeration.residual tail ∧
      executeWord prefix s = .normal before ∧ before.t+before.h=1 ∧
      out = ⟨before.h,before.w,before.d,0⟩ := by
  have hw : executeWord (Enumeration.word raw) s =
      .halted (Enumeration.residual tail) out := by
    simpa only [h, residualWordResult] using executeCandidate_word raw s
  exact executeWord_halt_witness _ _ s out hw

/-- Any encoded nonempty prefix is consumed with its terminal residual retained. -/
theorem candidate_encoded_word (c : Enumeration.Command) (cs : List Enumeration.Command)
    (tail : Nat) (s : PA196.Commands.Store) :
    residualWordResult (executeCandidate (Enumeration.encodeWord (c::cs) tail - 1) s) =
      executeWord ((c::cs) ++ Enumeration.residual tail) s := by
  rw [← executeCandidate_word, Enumeration.word_candidate]

end K214.Source
