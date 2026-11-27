module
public import Champion.K214.Source.FiniteSchedule

/-! A normal finite schedule consumes at least one primitive step per candidate. -/

public section
namespace K214.Source
open M6.Source

/-- The duration lower bound is constructed from actual positive candidate traces. -/
theorem schedule_normal_duration (count n final : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .normal final out) :
    ∃ m, count ≤ m ∧ Steps Program.sites m
      (commandConfig 25 n 0 0 s) (commandConfig 25 final 0 0 out) := by
  induction count generalizing n s with
  | zero =>
    have he : n = final ∧ s = out := by
      simpa only [executeSchedule, ScheduleResult.normal.injEq] using h
    refine ⟨0,by omega,?_⟩
    simpa only [he.1, he.2] using
      (Steps.refl (commandConfig 25 n 0 0 s) :
        Steps Program.sites 0 (commandConfig 25 n 0 0 s) (commandConfig 25 n 0 0 s))
  | succ count ih =>
    cases hc : executeCandidate n s with
    | normal after =>
      have hr : executeSchedule count (n+1) after = .normal final out := by
        simpa only [executeSchedule, hc] using h
      obtain ⟨k,hk,ht⟩ := ih (n+1) after hr
      obtain ⟨m,hm,hs⟩ := candidate_normal_steps n s after hc
      exact ⟨m+k,by omega,hs.append ht⟩
    | halted pointer after => simp [executeSchedule, hc] at h

end K214.Source
