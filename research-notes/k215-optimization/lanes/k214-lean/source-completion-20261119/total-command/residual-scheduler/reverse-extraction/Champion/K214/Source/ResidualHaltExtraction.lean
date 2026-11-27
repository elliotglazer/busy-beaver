module
public import Champion.K214.Source.SourceHaltExtraction

/-! Exact residual-entry decomposition, including a later halt after residual exhaustion. -/

public section
namespace K214.Source
open M6.Source

theorem source_steps_run (sites : Array Site) (length : Nat) (c : Configuration) :
    Steps sites length c (run sites length c) := by
  induction length generalizing c with
  | zero => exact Steps.refl _
  | succ length ih => exact Steps.cons (ih (step sites c))

theorem source_run_add (sites : Array Site) (m k : Nat) (c : Configuration) :
    run sites (m+k) c = run sites k (run sites m c) := by
  induction m generalizing c with
  | zero => simp only [Nat.zero_add, run]
  | succ m ih => simpa only [Nat.succ_add, run] using ih (step sites c)

/-- A finite trace ending at an actual instruction control preserves future halting exactly. -/
theorem source_halts_at_after_steps_iff {sites : Array Site} {a : Configuration}
    {length pc : Nat} {registers : Registers}
    (prefix : Steps sites length a ⟨.at pc,registers⟩) :
    M6.Source.Halts sites a ↔ M6.Source.Halts sites ⟨.at pc,registers⟩ := by
  constructor
  · rintro ⟨t,r,halted⟩
    have hlt : length < t := by
      by_contra hn
      exact source_at_not_after_halt halted prefix (by omega)
    have length_eq : length+(t-length)=t := by omega
    have tail_run : run sites (t-length) ⟨.at pc,registers⟩ = ⟨.halted,r⟩ := by
      calc
        run sites (t-length) ⟨.at pc,registers⟩ =
            run sites (t-length) (run sites length a) := by rw [prefix.eq_run]
        _ = run sites (length+(t-length)) a := (source_run_add sites length (t-length) a).symm
        _ = run sites t a := by rw [length_eq]
        _ = ⟨.halted,r⟩ := halted.eq_run
    refine ⟨t-length,r,?_⟩
    simpa only [tail_run] using source_steps_run sites (t-length) ⟨.at pc,registers⟩
  · rintro ⟨t,r,halted⟩
    exact ⟨length+t,r,prefix.append halted⟩

/-- A residual may halt itself, or exhaust and continue the actual fresh scheduler. -/
theorem residual_boundary_halts_iff (n pointer : Nat) (s : PA196.Commands.Store) :
    M6.Source.Halts Program.sites (commandConfig 25 n pointer 0 s) ↔
      match executeResidual pointer s with
      | .normal out => M6.Source.Halts Program.sites (commandConfig 25 n 0 0 out)
      | .halted _ _ => True := by
  obtain ⟨m,hm,hs⟩ := residual_steps n pointer s
  cases hr : executeResidual pointer s with
  | normal out =>
    have prefix : Steps Program.sites m (commandConfig 25 n pointer 0 s)
        (commandConfig 25 n 0 0 out) := by
      simpa only [hr, residualResultConfig] using hs
    exact source_halts_at_after_steps_iff prefix
  | halted tail out =>
    constructor
    · intro _; trivial
    · intro _
      refine ⟨m,commandRegisters n tail 0 out,?_⟩
      simpa only [hr, residualResultConfig] using hs

/-- Consume normal residual exhaustion to extract its subsequent actual finite schedule. -/
theorem residual_normal_halt_schedule (n pointer : Nat) (s out : PA196.Commands.Store)
    (normal : executeResidual pointer s = .normal out)
    (halted : M6.Source.Halts Program.sites (commandConfig 25 n pointer 0 s)) :
    ∃ count final tail finalStore, executeSchedule count n out = .halted final tail finalStore := by
  have fresh : M6.Source.Halts Program.sites (commandConfig 25 n 0 0 out) := by
    simpa only [normal] using (residual_boundary_halts_iff n pointer s).mp halted
  exact (fresh_boundary_halts_iff_schedule n out).mp fresh

end K214.Source
