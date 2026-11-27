module
public import Champion.K214.Source.ResidualHaltExtraction

public section

#check K214.Source.schedule_normal_duration
#print axioms K214.Source.schedule_normal_duration
#check K214.Source.source_halted_step
#print axioms K214.Source.source_halted_step
#check K214.Source.source_halted_steps_extend
#print axioms K214.Source.source_halted_steps_extend
#check K214.Source.source_at_not_after_halt
#print axioms K214.Source.source_at_not_after_halt
#check K214.Source.halting_trace_schedule
#print axioms K214.Source.halting_trace_schedule
#check K214.Source.halting_trace_schedule_exact
#print axioms K214.Source.halting_trace_schedule_exact
#check K214.Source.halting_trace_shift_witness
#print axioms K214.Source.halting_trace_shift_witness
#check K214.Source.fresh_boundary_halts_iff_schedule
#print axioms K214.Source.fresh_boundary_halts_iff_schedule
#check K214.Source.source_steps_run
#print axioms K214.Source.source_steps_run
#check K214.Source.source_run_add
#print axioms K214.Source.source_run_add
#check K214.Source.source_halts_at_after_steps_iff
#print axioms K214.Source.source_halts_at_after_steps_iff
#check K214.Source.residual_boundary_halts_iff
#print axioms K214.Source.residual_boundary_halts_iff
#check K214.Source.residual_normal_halt_schedule
#print axioms K214.Source.residual_normal_halt_schedule

open M6.Source K214.Source

example (n t : Nat) (s : PA196.Commands.Store) (r : Registers)
    (h : Steps Program.sites t (commandConfig 25 n 0 0 s) ⟨.halted,r⟩) :
    ∃ final tail out, executeSchedule (t+1) n s = .halted final tail out ∧
      r = commandRegisters final tail 0 out :=
  halting_trace_schedule_exact n t s r h

example (n t : Nat) (s : PA196.Commands.Store) (r : Registers)
    (h : Steps Program.sites t (commandConfig 25 n 0 0 s) ⟨.halted,r⟩) :
    ∃ completed before prefix atShift tail out, completed ≤ t ∧
      executeSchedule completed n s = .normal (n+completed) before ∧
      executeCandidate (n+completed) before = .halted tail out ∧
      Enumeration.word (n+completed) = prefix ++ .shift :: Enumeration.residual tail ∧
      executeWord prefix before = .normal atShift ∧ atShift.t+atShift.h=1 ∧
      out = ⟨atShift.h,atShift.w,atShift.d,0⟩ ∧
      r = commandRegisters (n+completed+1) tail 0 out :=
  halting_trace_shift_witness n t s r h

example (n pointer : Nat) (s : PA196.Commands.Store) :
    M6.Source.Halts Program.sites (commandConfig 25 n pointer 0 s) ↔
      match executeResidual pointer s with
      | .normal out => M6.Source.Halts Program.sites (commandConfig 25 n 0 0 out)
      | .halted _ _ => True :=
  residual_boundary_halts_iff n pointer s
