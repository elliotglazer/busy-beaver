module
public import Champion.K214.Source.CommandScheduler

/-! Finite execution of the actual command operation, with an unconsumed halt tail. -/

@[expose] public section
namespace K214.Source
open M6.Source

inductive WordResult where
  | normal (store : PA196.Commands.Store)
  | halted (remaining : List Enumeration.Command) (store : PA196.Commands.Store)

/-- Stop at the first actual halt; otherwise carry the complete store onward. -/
def executeWord : List Enumeration.Command → PA196.Commands.Store → WordResult
  | [], s => .normal s
  | c :: cs, s =>
      match executeCommand c s with
      | .normal out => executeWord cs out
      | .halted out => .halted cs out

theorem executeWord_append (cs ds : List Enumeration.Command) (s : PA196.Commands.Store) :
    executeWord (cs ++ ds) s =
      match executeWord cs s with
      | .normal out => executeWord ds out
      | .halted rest out => .halted (rest ++ ds) out := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases hc : executeCommand c s with
    | normal out => simpa only [List.cons_append, executeWord, hc] using ih out
    | halted out => simp only [List.cons_append, executeWord, hc]

/-- The exact command and store of any halted command result. -/
theorem executeCommand_halted (c : Enumeration.Command) (s out : PA196.Commands.Store)
    (h : executeCommand c s = .halted out) :
    c = .shift ∧ s.t+s.h=1 ∧ out = ⟨s.h,s.w,s.d,0⟩ := by
  cases c with
  | shift =>
    by_cases hs : s.t+s.h=1
    · have ho : (⟨s.h,s.w,s.d,0⟩ : PA196.Commands.Store) = out := by
        simpa only [executeCommand, hs, ↓reduceIte, CommandResult.halted.injEq] using h
      exact ⟨rfl,hs,ho.symm⟩
    · simp [executeCommand, hs] at h
  | mp x => simp [executeCommand] at h
  | ax c x y => simp [executeCommand] at h

/-- An early halt exposes its exact Shift, successful prefix and final raw store. -/
theorem executeWord_halt_witness (cs rest : List Enumeration.Command)
    (s out : PA196.Commands.Store) (h : executeWord cs s = .halted rest out) :
    ∃ before prefix, cs = prefix ++ .shift :: rest ∧
      executeWord prefix s = .normal before ∧ before.t+before.h=1 ∧
      out = ⟨before.h,before.w,before.d,0⟩ := by
  induction cs generalizing s with
  | nil => cases h
  | cons c cs ih =>
    cases hc : executeCommand c s with
    | normal after =>
      have ht : executeWord cs after = .halted rest out := by
        simpa only [executeWord, hc] using h
      obtain ⟨before,prefix,hword,hprefix,hguard,hout⟩ := ih after ht
      refine ⟨before,c::prefix,?_,?_,hguard,hout⟩
      · simpa only [List.cons_append] using congrArg (List.cons c) hword
      · simpa only [executeWord, hc] using hprefix
    | halted after =>
      have he : cs = rest ∧ after = out := by
        simpa only [executeWord, hc, WordResult.halted.injEq] using h
      obtain ⟨hcommand,hguard,hout⟩ := executeCommand_halted c s after hc
      refine ⟨s,[],?_,rfl,hguard,he.2.symm.trans hout⟩
      simp only [List.nil_append, hcommand, he.1]

end K214.Source
