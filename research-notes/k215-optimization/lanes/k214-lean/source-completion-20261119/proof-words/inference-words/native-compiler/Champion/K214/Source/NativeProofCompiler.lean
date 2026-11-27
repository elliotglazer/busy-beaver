module
public import Champion.K214.Source.NativeInferenceWords
public import Champion.K214.Source.NativeRowWords
public import K214NativeCalculus.SourceBinding

/-!
Structural compilation of actual finite NativeProof trees. Source preparation only:
the native calculus dependency is pending independent review, and no elaboration
or execution has been performed. This module is outside production integration.
-/

@[expose] public section
namespace K214.Source.ProofWords
set_option autoImplicit false
open M6.Source M6.Source.Cantor K214.Numeric PA196.Logic
open K214.CalculusAdapter (NativeProof)

/-- A halt leaves all appended commands unconsumed. -/
theorem append_halted (cs ds rest : List Enumeration.Command)
    (s out : PA196.Commands.Store)
    (hc : executeWord cs s = .halted rest out) :
    executeWord (cs ++ ds) s = .halted (rest ++ ds) out := by
  rw [executeWord_append, hc]

/-- MP evaluates the implication first, then its antecedent, using the actual stack. -/
def nativeWord {n : Nat} : NativeProof n → List Enumeration.Command
  | @NativeProof.mp a b major minor =>
      (nativeWord major ++ push) ++ (nativeWord minor ++ savedMP b)
  | @NativeProof.all i a premise => nativeWord premise ++ generalize i
  | .h1 d h => select 6 d h 0
  | .h2 d a h => select 5 d h a
  | .h3 h d a => select 4 d h a
  | .h4 h d a => select 3 d h a
  | .h5 d h => select 2 d h 0
  | .h6 d a h => select 1 d h a
  | .r8 a b c u _ => selectRho8 a b c u
  | .gate a b c _ _ => selectGate a b c

/-- Normal return restores the caller's exact stack and both clean caches.
The second outcome is an actual first halt, with its actual remaining word. -/
theorem nativeWord_result {n : Nat} (p : NativeProof n) (t w : Nat) :
    executeWord (nativeWord p) ⟨t,w,0,0⟩ = .normal ⟨n,w,0,0⟩ ∨
    ∃ rest out, executeWord (nativeWord p) ⟨t,w,0,0⟩ = .halted rest out := by
  induction p generalizing t w with
  | @mp a b major minor ihMajor ihMinor =>
    change executeWord ((nativeWord major ++ push) ++ (nativeWord minor ++ savedMP b))
        ⟨t,w,0,0⟩ = .normal ⟨b,w,0,0⟩ ∨ _
    rcases ihMajor t w with hmajor | ⟨rest,out,hmajor⟩
    · have hsave : executeWord (nativeWord major ++ push) ⟨t,w,0,0⟩ =
          .normal ⟨0,pair (wim a b) w,0,0⟩ :=
        append_normal _ _ _ _ _ hmajor (push_total (wim a b) w 0 0)
      rcases ihMinor 0 (pair (wim a b) w) with hminor | ⟨rest,out,hminor⟩
      · by_cases ha : a = 1
        · right
          refine ⟨mpRemainder b,⟨a,pair (wim a b) w,0,0⟩,?_⟩
          rw [executeWord_append, hsave, executeWord_append, hminor,
            savedMP_result, if_pos ha]
        · left
          rw [executeWord_append, hsave, executeWord_append, hminor,
            savedMP_result, if_neg ha]
      · right
        refine ⟨rest ++ savedMP b,out,?_⟩
        rw [executeWord_append, hsave]
        exact append_halted _ _ _ _ _ hminor
    · right
      refine ⟨(rest ++ push) ++ (nativeWord minor ++ savedMP b),out,?_⟩
      exact append_halted _ _ _ _ _ (append_halted _ _ _ _ _ hmajor)
  | @all i a premise ih =>
    change executeWord (nativeWord premise ++ generalize i) ⟨t,w,0,0⟩ =
        .normal ⟨wal i a,w,0,0⟩ ∨ _
    rcases ih t w with h | ⟨rest,out,h⟩
    · exact Or.inl (append_normal _ _ _ _ _ h (generalize_total i a w 0 0))
    · exact Or.inr ⟨rest ++ generalize i,out,append_halted _ _ _ _ _ h⟩
  | h1 d h => exact Or.inl (select_head1 d h 0 t w)
  | h2 d a h => exact Or.inl (select_head2 d h a t w)
  | h3 h d a => exact Or.inl (select_head3 d h a t w)
  | h4 h d a => exact Or.inl (select_head4 d h a t w)
  | h5 d h =>
    left
    simpa only [nativeWord, K214.CalculusAdapter.SourceBinding.native_head5_eq] using
      select_head5 d h 0 t w
  | h6 d a h => exact Or.inl (select_head6 d h a t w)
  | r8 a b c u hu => exact Or.inl (select_rho8 a b c u t w hu)
  | gate a b c hca hcb =>
    left
    simpa only [nativeWord, K214.CalculusAdapter.SourceBinding.native_gate_eq] using
      select_guarded_gate a b c t w hca hcb

/-- A caller's continuation executes only after normal return. -/
theorem nativeWord_append_result {n : Nat} (p : NativeProof n) (t w : Nat)
    (tail : List Enumeration.Command) :
    executeWord (nativeWord p ++ tail) ⟨t,w,0,0⟩ = executeWord tail ⟨n,w,0,0⟩ ∨
    ∃ rest out, executeWord (nativeWord p) ⟨t,w,0,0⟩ = .halted rest out ∧
      executeWord (nativeWord p ++ tail) ⟨t,w,0,0⟩ = .halted (rest ++ tail) out := by
  rcases nativeWord_result p t w with h | ⟨rest,out,h⟩
  · left
    rw [executeWord_append, h]
  · exact Or.inr ⟨rest,out,h,append_halted _ _ _ _ _ h⟩

/-- The literal gate value is compiled through its actual native proof in either branch. -/
def nativeGateValueWord (a b c : Nat) : List Enumeration.Command :=
  nativeWord (K214.CalculusAdapter.SourceBinding.actualNativeGateValue a b c)

theorem nativeGateValueWord_result (a b c t w : Nat) :
    executeWord (nativeGateValueWord a b c) ⟨t,w,0,0⟩ =
      .normal ⟨gateValue a b c,w,0,0⟩ ∨
    ∃ rest out, executeWord (nativeGateValueWord a b c) ⟨t,w,0,0⟩ = .halted rest out :=
  nativeWord_result (K214.CalculusAdapter.SourceBinding.actualNativeGateValue a b c) t w

/-- Reset retains its actual stack extension, then establishes the compiler boundary. -/
def resetNativeWord {n : Nat} (p : NativeProof n) : List Enumeration.Command :=
  reset ++ nativeWord p

theorem resetNativeWord_result {n : Nat} (p : NativeProof n) (s : PA196.Commands.Store) :
    executeWord (resetNativeWord p) s = .normal ⟨n,(resetStore s).w,0,0⟩ ∨
    ∃ rest out, executeWord (resetNativeWord p) s = .halted rest out := by
  simp only [resetNativeWord, executeWord_append, reset_normal]
  simpa only [reset_store] using
    nativeWord_result p (gateValue s.h s.d 0)
      ((nativeHeads s.d s.h 0 s.d s.h ++ [s.t]).foldr pair s.w)

end K214.Source.ProofWords
