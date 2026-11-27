module
public import Champion.K214.Source.ScheduleProgress
public import M6.Source.Determinism

/-! Exhaustive extraction from literal primitive source halting traces. -/

public section
namespace K214.Source
open M6.Source

/-- Absorption follows from the actual source step definition, including all registers. -/
theorem source_halted_step (sites : Array Site) (r : Registers) :
    step sites ⟨.halted,r⟩ = ⟨.halted,r⟩ := rfl

theorem source_halted_steps_extend {sites : Array Site} {a : Configuration}
    {t m : Nat} {r : Registers} (h : Steps sites t a ⟨.halted,r⟩) (hle : t ≤ m) :
    Steps sites m a ⟨.halted,r⟩ := by
  have extra := stable_steps (source_halted_step sites r) (m-t)
  have length : t+(m-t)=m := by omega
  simpa only [length] using h.append extra

/-- A later at-control contradicts the exact earlier absorbing halt, by source determinism. -/
theorem source_at_not_after_halt {sites : Array Site} {a : Configuration}
    {t m pc : Nat} {r registers : Registers}
    (halted : Steps sites t a ⟨.halted,r⟩)
    (active : Steps sites m a ⟨.at pc,registers⟩) (hle : t ≤ m) : False := by
  have extended := source_halted_steps_extend halted hle
  have same : (⟨.at pc,registers⟩ : Configuration) = ⟨.halted,r⟩ :=
    active.eq_run.symm.trans extended.eq_run
  have controls : Control.at pc = Control.halted := congrArg Configuration.control same
  cases controls

/-- Any t-step primitive halt occurs in the actual schedule of at most t+1 candidates. -/
theorem halting_trace_schedule (n t : Nat) (s : PA196.Commands.Store) (r : Registers)
    (h : Steps Program.sites t (commandConfig 25 n 0 0 s) ⟨.halted,r⟩) :
    ∃ final tail out, executeSchedule (t+1) n s = .halted final tail out := by
  cases hs : executeSchedule (t+1) n s with
  | normal final out =>
    obtain ⟨m,hm,ht⟩ := schedule_normal_duration (t+1) n final s out hs
    exact False.elim (source_at_not_after_halt h ht (by omega))
  | halted final tail out => exact ⟨final,tail,out,rfl⟩

/-- The extracted scheduler halt has the same full register file as the primitive trace. -/
theorem halting_trace_schedule_exact (n t : Nat) (s : PA196.Commands.Store) (r : Registers)
    (h : Steps Program.sites t (commandConfig 25 n 0 0 s) ⟨.halted,r⟩) :
    ∃ final tail out, executeSchedule (t+1) n s = .halted final tail out ∧
      r = commandRegisters final tail 0 out := by
  obtain ⟨final,tail,out,hs⟩ := halting_trace_schedule n t s r h
  obtain ⟨_,_,m,_,ht⟩ := schedule_halted_steps (t+1) n final tail s out hs
  have same := stable_outcomes_unique h ht
    (source_halted_step Program.sites r)
    (source_halted_step Program.sites (commandRegisters final tail 0 out))
  exact ⟨final,tail,out,hs,congrArg Configuration.registers same⟩

/-- Extract the actual completed candidates, carried store, Shift and unconsumed word. -/
theorem halting_trace_shift_witness (n t : Nat) (s : PA196.Commands.Store) (r : Registers)
    (h : Steps Program.sites t (commandConfig 25 n 0 0 s) ⟨.halted,r⟩) :
    ∃ completed before prefix atShift tail out, completed ≤ t ∧
      executeSchedule completed n s = .normal (n+completed) before ∧
      executeCandidate (n+completed) before = .halted tail out ∧
      Enumeration.word (n+completed) = prefix ++ .shift :: Enumeration.residual tail ∧
      executeWord prefix before = .normal atShift ∧ atShift.t+atShift.h=1 ∧
      out = ⟨atShift.h,atShift.w,atShift.d,0⟩ ∧
      r = commandRegisters (n+completed+1) tail 0 out := by
  obtain ⟨final,tail,out,hs,hregisters⟩ := halting_trace_schedule_exact n t s r h
  obtain ⟨completed,before,hlt,hfinal,hprefix,hcandidate⟩ :=
    schedule_halt_witness (t+1) n final tail s out hs
  obtain ⟨atShift,prefix,hword,hcommands,hguard,hout⟩ :=
    candidate_halt_witness (n+completed) tail before out hcandidate
  refine ⟨completed,before,prefix,atShift,tail,out,by omega,hprefix,hcandidate,
    hword,hcommands,hguard,hout,?_⟩
  simpa only [hfinal] using hregisters

/-- Exact source halting at a fresh boundary is equivalent to an actual finite schedule halt. -/
theorem fresh_boundary_halts_iff_schedule (n : Nat) (s : PA196.Commands.Store) :
    M6.Source.Halts Program.sites (commandConfig 25 n 0 0 s) ↔
      ∃ count final tail out, executeSchedule count n s = .halted final tail out := by
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨final,tail,out,hs⟩ := halting_trace_schedule n t s r h
    exact ⟨t+1,final,tail,out,hs⟩
  · rintro ⟨count,final,tail,out,hs⟩
    obtain ⟨_,_,m,_,ht⟩ := schedule_halted_steps count n final tail s out hs
    exact ⟨m,commandRegisters final tail 0 out,ht⟩

end K214.Source
