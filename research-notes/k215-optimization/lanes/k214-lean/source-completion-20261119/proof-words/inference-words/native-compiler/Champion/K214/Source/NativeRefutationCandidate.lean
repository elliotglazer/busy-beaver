module
public import Champion.K214.Source.NativeProofCompiler
public import Champion.K214.Source.FreshScheduler

/-! Concrete encoded refutation candidates for actual NativeProof 1 inputs.
Source prepared, dependency review pending, uncompiled; no production promotion. -/

@[expose] public section
namespace K214.Source.ProofWords
set_option autoImplicit false
open M6.Source
open K214.CalculusAdapter (NativeProof)

/-- The final detector is used only if compilation returns normally. -/
def refutationWord (p : NativeProof 1) : List Enumeration.Command :=
  resetNativeWord p ++ [.shift]

theorem refutationWord_cons (p : NativeProof 1) :
    refutationWord p = .ax 0 0 0 :: (nativeWord p ++ [.shift]) := by
  simp only [refutationWord, resetNativeWord, reset, List.cons_append, List.nil_append]

/-- An earlier actual halt or the final detector halts from every incoming store. -/
theorem refutationWord_halts (p : NativeProof 1) (s : PA196.Commands.Store) :
    ∃ rest out, executeWord (refutationWord p) s = .halted rest out := by
  rcases resetNativeWord_result p s with h | ⟨rest,out,h⟩
  · refine ⟨[],⟨0,(resetStore s).w,0,0⟩,?_⟩
    rw [refutationWord, executeWord_append, h]
    simpa only [if_pos (show (1:Nat)=1 from rfl)] using detector 1 (resetStore s).w
  · exact ⟨rest ++ [.shift],out,append_halted _ _ _ _ _ h⟩

/-- The witness is the actual first Shift with top plus cache equal to one. -/
theorem refutationWord_halt_witness (p : NativeProof 1) (s : PA196.Commands.Store) :
    ∃ rest out before prefix,
      refutationWord p = prefix ++ .shift :: rest ∧
      executeWord prefix s = .normal before ∧ before.t + before.h = 1 ∧
      out = ⟨before.h,before.w,before.d,0⟩ ∧
      executeWord (refutationWord p) s = .halted rest out := by
  obtain ⟨rest,out,h⟩ := refutationWord_halts p s
  obtain ⟨before,prefix,hword,hprefix,hgate,hout⟩ :=
    executeWord_halt_witness _ _ s out h
  exact ⟨rest,out,before,prefix,hword,hprefix,hgate,hout,h⟩

/-- The terminal residual is arbitrary and remains unconsumed after the first halt. -/
def refutationCandidate (p : NativeProof 1) (tail : Nat) : Nat :=
  Enumeration.encodeWord (refutationWord p) tail - 1

theorem refutationCandidate_word (p : NativeProof 1) (tail : Nat)
    (s : PA196.Commands.Store) :
    residualWordResult (executeCandidate (refutationCandidate p tail) s) =
      executeWord (refutationWord p ++ Enumeration.residual tail) s := by
  rw [refutationCandidate, refutationWord_cons]
  exact candidate_encoded_word (.ax 0 0 0) (nativeWord p ++ [.shift]) tail s

/-- Candidate coverage is proved by encoding the nonempty word, never assumed. -/
theorem refutationCandidate_halts (p : NativeProof 1) (tail : Nat)
    (s : PA196.Commands.Store) :
    ∃ pointer out, executeCandidate (refutationCandidate p tail) s = .halted pointer out := by
  obtain ⟨rest,out,h⟩ := refutationWord_halts p s
  have hencoded := refutationCandidate_word p tail s
  rw [executeWord_append, h] at hencoded
  cases hc : executeCandidate (refutationCandidate p tail) s with
  | normal out' =>
    have hbad : WordResult.normal out' = .halted (rest ++ Enumeration.residual tail) out := by
      simpa only [hc, residualWordResult] using hencoded
    cases hbad
  | halted pointer out' =>
    exact ⟨pointer,out',by simp only [hc]⟩

/-- Consume the actual candidate scheduler to obtain finite source-program steps. -/
theorem refutationCandidate_steps (p : NativeProof 1) (tail : Nat)
    (s : PA196.Commands.Store) :
    ∃ pointer out m, 0 < m ∧ Steps Program.sites m
      (commandConfig 25 (refutationCandidate p tail) 0 0 s)
      ⟨.halted,commandRegisters (refutationCandidate p tail + 1) pointer 0 out⟩ := by
  obtain ⟨pointer,out,h⟩ := refutationCandidate_halts p tail s
  obtain ⟨m,hm,hs⟩ := candidate_halted_steps (refutationCandidate p tail) pointer s out h
  exact ⟨pointer,out,m,hm,hs⟩

end K214.Source.ProofWords
