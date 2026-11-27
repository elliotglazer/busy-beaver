module
public import Champion.K214.Source.FiniteSchedule

public section

#check K214.Source.executeWord
#print axioms K214.Source.executeWord
#check K214.Source.executeWord_append
#print axioms K214.Source.executeWord_append
#check K214.Source.executeWord_halt_witness
#print axioms K214.Source.executeWord_halt_witness
#check K214.Source.executeResidual
#print axioms K214.Source.executeResidual
#check K214.Source.executeResidual_word
#print axioms K214.Source.executeResidual_word
#check K214.Source.executeResidual_normal_iff
#print axioms K214.Source.executeResidual_normal_iff
#check K214.Source.residual_steps
#print axioms K214.Source.residual_steps
#check K214.Source.residual_halt_witness
#print axioms K214.Source.residual_halt_witness
#check K214.Source.residual_halt_pointer_lt
#print axioms K214.Source.residual_halt_pointer_lt
#check K214.Source.executeCandidate_word
#print axioms K214.Source.executeCandidate_word
#check K214.Source.candidate_steps
#print axioms K214.Source.candidate_steps
#check K214.Source.candidate_encoded_word
#print axioms K214.Source.candidate_encoded_word
#check K214.Source.executeSchedule
#print axioms K214.Source.executeSchedule
#check K214.Source.schedule_steps
#print axioms K214.Source.schedule_steps
#check K214.Source.schedule_normal_steps
#print axioms K214.Source.schedule_normal_steps
#check K214.Source.schedule_halted_steps
#print axioms K214.Source.schedule_halted_steps
#check K214.Source.schedule_halt_witness
#print axioms K214.Source.schedule_halt_witness

open M6.Source K214.Source

example (n pointer : Nat) (s : PA196.Commands.Store) :
    ∃ m, (0 < pointer → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n pointer 0 s)
        (residualResultConfig n (executeResidual pointer s)) :=
  residual_steps n pointer s

example (raw : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m (commandConfig 25 raw 0 0 s)
      (residualResultConfig (raw+1) (executeCandidate raw s)) :=
  candidate_steps raw s

example (count n : Nat) (s : PA196.Commands.Store) :
    ∃ m, (0 < count → 0 < m) ∧
      Steps Program.sites m (commandConfig 25 n 0 0 s)
        (scheduleResultConfig (executeSchedule count n s)) :=
  schedule_steps count n s

example (count n final tail : Nat) (s out : PA196.Commands.Store)
    (h : executeSchedule count n s = .halted final tail out) :
    ∃ completed before, completed < count ∧ final = n+completed+1 ∧
      executeSchedule completed n s = .normal (n+completed) before ∧
      executeCandidate (n+completed) before = .halted tail out :=
  schedule_halt_witness count n final tail s out h
