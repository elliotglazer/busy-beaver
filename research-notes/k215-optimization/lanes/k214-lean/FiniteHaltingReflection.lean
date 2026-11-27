module
public import M6.Zip

/-! Constructive reflection of a finite physical halt through a positive
simulation. The generic hypotheses are local simulation data, not claims
that any specific machine or source calculus has already been verified. -/
@[expose] public section
namespace ChampionLean.FiniteHaltingReflection
open M6.Zip

/-- A total source step iterated a specified finite number of times. -/
def iterate {S : Type} (next : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iterate next n (next s)

/-- A finite physical halt bounds the number of nonhalting source steps,
provided each such step makes positive physical progress. -/
theorem halts_reflects {S : Type} {M : TMN}
    (next : S → S) (halted : S → Prop) [∀ s, Decidable (halted s)]
    (Rel : S → Conf → Prop)
    (progress : ∀ s c, Rel s c → ¬ halted s →
      ∃ d, Reach1 M c d ∧ Rel (next s) d)
    {s : S} {c : Conf} (hc : Rel s c) (hh : Halts M c) :
    ∃ n, halted (iterate next n s) := by
  obtain ⟨terminal,⟨t,hr⟩,hs⟩ := hh
  have reflect : ∀ t s c, Rel s c → run M t c = some terminal →
      ∃ n, halted (iterate next n s) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro s c hc hr
      by_cases hz : halted s
      · exact ⟨0,hz⟩
      · obtain ⟨d,⟨k,hmove⟩,hd⟩ := progress s c hc hz
        by_cases hkt : k < t
        · have hle : k + 1 ≤ t := by omega
          obtain ⟨remaining,heq⟩ := Nat.exists_eq_add_of_le hle
          have htail : run M remaining d = some terminal := by
            rw [heq,run_add,hmove] at hr
            exact hr
          obtain ⟨n,hn⟩ := ih remaining (by omega) (next s) d hd htail
          exact ⟨n+1,hn⟩
        · have hle : t ≤ k := by omega
          obtain ⟨remaining,heq⟩ := Nat.exists_eq_add_of_le hle
          have hlong : run M (t + (remaining + 1)) c = some d := by
            simpa only [heq, Nat.add_assoc] using hmove
          rw [run_add,hr] at hlong
          simp only [run,hs] at hlong
          cases hlong
  exact reflect t s c hc hr

end ChampionLean.FiniteHaltingReflection
