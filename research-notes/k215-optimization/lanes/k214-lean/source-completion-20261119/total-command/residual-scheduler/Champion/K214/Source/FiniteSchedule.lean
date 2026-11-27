module
public import Champion.K214.Source.FreshScheduler

/-! Finite fresh-candidate scheduling with the actual store carried between candidates. -/

@[expose] public section
namespace K214.Source
open M6.Source

inductive ScheduleResult where
  | normal (counter : Nat) (store : PA196.Commands.Store)
  | halted (counter pointer : Nat) (store : PA196.Commands.Store)

/-- Execute at most count fresh candidates, stopping at the first actual halt. -/
def executeSchedule : Nat → Nat → PA196.Commands.Store → ScheduleResult
  | 0, n, s => .normal n s
  | count+1, n, s =>
      match executeCandidate n s with
      | .normal out => executeSchedule count (n+1) out
      | .halted pointer out => .halted (n+1) pointer out

def scheduleResultConfig : ScheduleResult → Configuration
  | .normal n out => commandConfig 25 n 0 0 out
  | .halted n pointer out => ⟨.halted,commandRegisters n pointer 0 out⟩

/-- Every finite candidate interval has its exact source execution, including early halt. -/
theorem schedule_steps (count n : Nat) (s : PA196.Commands.Store) :
    ∃ m, (0 < count → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n 0 0 s)
        (scheduleResultConfig (executeSchedule count n s)) := by
  induction count generalizing n s with
  | zero => exact ⟨0,by omega,Steps.refl _⟩
  | succ count ih =>
    obtain ⟨m,hm,hs⟩ := candidate_steps n s
    cases hc : executeCandidate n s with
    | normal out =>
      have hs' : Steps Program.sites m (commandConfig 25 n 0 0 s)
          (commandConfig 25 (n+1) 0 0 out) := by
        simpa only [hc, residualResultConfig] using hs
      obtain ⟨k,hk,ht⟩ := ih (n+1) out
      refine ⟨m+k,by omega,?_⟩
      simpa only [executeSchedule, hc] using hs'.append ht
    | halted pointer out =>
      refine ⟨m,by omega,?_⟩
      simpa only [executeSchedule, hc, residualResultConfig, scheduleResultConfig] using hs

/-- Normal exhaustion advances the counter by exactly the requested number of candidates. -/
theorem schedule_normal_counter (count n final : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .normal final out) : final = n+count := by
  induction count generalizing n s with
  | zero =>
    have he : n = final ∧ s = out := by
      simpa only [executeSchedule, ScheduleResult.normal.injEq] using h
    omega
  | succ count ih =>
    cases hc : executeCandidate n s with
    | normal after =>
      have hr : executeSchedule count (n+1) after = .normal final out := by
        simpa only [executeSchedule, hc] using h
      have hf := ih (n+1) after hr
      omega
    | halted pointer after => simp [executeSchedule, hc] at h

/-- An early halt occurs after at least one and at most count counter increments. -/
theorem schedule_halted_counter (count n final tail : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .halted final tail out) :
    n < final ∧ final ≤ n+count := by
  induction count generalizing n s with
  | zero => simp [executeSchedule] at h
  | succ count ih =>
    cases hc : executeCandidate n s with
    | normal after =>
      have hr : executeSchedule count (n+1) after = .halted final tail out := by
        simpa only [executeSchedule, hc] using h
      have hf := ih (n+1) after hr
      omega
    | halted pointer after =>
      have he : n+1 = final ∧ pointer = tail ∧ after = out := by
        simpa only [executeSchedule, hc, ScheduleResult.halted.injEq] using h
      omega

theorem schedule_normal_steps (count n final : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .normal final out) :
    final = n+count ∧ ∃ m, (0 < count → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n 0 0 s) (commandConfig 25 final 0 0 out) := by
  refine ⟨schedule_normal_counter count n final s out h,?_⟩
  simpa only [h, scheduleResultConfig] using schedule_steps count n s

theorem schedule_halted_steps (count n final tail : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .halted final tail out) :
    n < final ∧ final ≤ n+count ∧ ∃ m, 0 < m ∧
      Steps Program.sites m (commandConfig 25 n 0 0 s)
        ⟨.halted,commandRegisters final tail 0 out⟩ := by
  obtain ⟨hlo,hhi⟩ := schedule_halted_counter count n final tail s out h
  obtain ⟨m,hm,hs⟩ := schedule_steps count n s
  refine ⟨hlo,hhi,m,hm (by omega),?_⟩
  simpa only [h, scheduleResultConfig] using hs

/-- Identify the exact carried store and candidate at the first scheduled halt. -/
theorem schedule_halt_witness (count n final tail : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .halted final tail out) :
    ∃ completed before, completed < count ∧ final = n+completed+1 ∧
      executeSchedule completed n s = .normal (n+completed) before ∧
      executeCandidate (n+completed) before = .halted tail out := by
  induction count generalizing n s with
  | zero => simp [executeSchedule] at h
  | succ count ih =>
    cases hc : executeCandidate n s with
    | normal after =>
      have hr : executeSchedule count (n+1) after = .halted final tail out := by
        simpa only [executeSchedule, hc] using h
      obtain ⟨completed,before,hlt,hfinal,hprefix,hcandidate⟩ := ih (n+1) after hr
      have hn : (n+1)+completed = n+(completed+1) := by omega
      refine ⟨completed+1,before,by omega,by omega,?_,?_⟩
      · simpa only [executeSchedule, hc, hn] using hprefix
      · simpa only [hn] using hcandidate
    | halted pointer after =>
      have he : n+1 = final ∧ pointer = tail ∧ after = out := by
        simpa only [executeSchedule, hc, ScheduleResult.halted.injEq] using h
      refine ⟨0,s,by omega,by omega,?_,?_⟩
      · simp only [executeSchedule, Nat.add_zero]
      · simpa only [Nat.add_zero, he.2.1, he.2.2] using hc

end K214.Source
