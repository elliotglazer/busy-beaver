module
public import Champion.K214.Source.NativeInferenceWords
public import Champion.K214.Source.ResetRowWords

/-! Concrete consumers of native row words, GEN and one actual MP inference.
These are fixed word constructions, not a derivation grammar or a Prov compiler. -/

@[expose] public section
namespace K214.Source.ProofWords
open M6.Source M6.Source.Cantor K214.Numeric PA196.Logic

def generalizedHeadWord (row : HeadRow) (D H A i : Nat) : List Enumeration.Command :=
  headWord row D H A ++ generalize i

theorem generalizedHeadWord_total (row : HeadRow) (D H A i t w : Nat) :
    executeWord (generalizedHeadWord row D H A i) ⟨t,w,0,0⟩ =
      .normal ⟨wal i (headFormula row D H A),w,0,0⟩ :=
  append_normal _ _ _ _ _ (headWord_total row D H A t w)
    (generalize_total i (headFormula row D H A) w 0 0)

def resetGeneralizedHeadWord (row : HeadRow) (D H A i : Nat) : List Enumeration.Command :=
  reset ++ generalizedHeadWord row D H A i

theorem resetGeneralizedHeadWord_total (row : HeadRow) (D H A i : Nat)
    (s : PA196.Commands.Store) :
    executeWord (resetGeneralizedHeadWord row D H A i) s =
      .normal ⟨wal i (headFormula row D H A),(resetStore s).w,0,0⟩ :=
  append_normal _ _ _ _ _ (reset_normal s)
    (generalizedHeadWord_total row D H A i (resetStore s).t (resetStore s).w)

/-- The literal consequent of native H6(i,a,b), with antecedent U(i,a). -/
def head6Consequent (i a b : Nat) : Nat := wim (wal i (wim a b)) (wal i b)

/-- Generate H6, save it, generate and save the generalized native row, then MP. -/
def head6ApplyWord (row : HeadRow) (D H A i b : Nat) : List Enumeration.Command :=
  let a := headFormula row D H A
  (((select 1 i b a ++ push) ++ generalizedHeadWord row D H A i) ++ push) ++
    mpSuffix (head6Consequent i a b)

/-- This MP antecedent is at least two, so the concrete word always returns normally. -/
theorem head6ApplyWord_total (row : HeadRow) (D H A i b t w : Nat) :
    executeWord (head6ApplyWord row D H A i b) ⟨t,w,0,0⟩ =
      .normal ⟨head6Consequent i (headFormula row D H A) b,w,0,0⟩ := by
  let a := headFormula row D H A
  let q := wim (wal i a) (head6Consequent i a b)
  have hq : executeWord (select 1 i b a) ⟨t,w,0,0⟩ = .normal ⟨q,w,0,0⟩ := by
    simpa only [q, head6, head6Consequent] using select_head6 i b a t w
  have hsave := append_normal _ _ _ _ _ hq (push_total q w 0 0)
  have hgen := append_normal _ _ _ _ _ hsave
    (generalizedHeadWord_total row D H A i 0 (pair q w))
  have hsaveAntecedent := append_normal _ _ _ _ _ hgen
    (push_total (wal i a) (pair q w) 0 0)
  have ha : wal i a ≠ 1 := by
    have hbound := universal_ge_two i a
    omega
  exact append_normal _ _ _ _ _ hsaveAntecedent
    (mpSuffix_normal (wal i a) (head6Consequent i a b) w ha)

def resetHead6ApplyWord (row : HeadRow) (D H A i b : Nat) : List Enumeration.Command :=
  reset ++ head6ApplyWord row D H A i b

theorem resetHead6ApplyWord_total (row : HeadRow) (D H A i b : Nat)
    (s : PA196.Commands.Store) :
    executeWord (resetHead6ApplyWord row D H A i b) s =
      .normal ⟨head6Consequent i (headFormula row D H A) b,(resetStore s).w,0,0⟩ :=
  append_normal _ _ _ _ _ (reset_normal s)
    (head6ApplyWord_total row D H A i b (resetStore s).t (resetStore s).w)

def inferenceCandidate (row : HeadRow) (D H A i b : Nat) : Nat :=
  Enumeration.encodeWord (resetHead6ApplyWord row D H A i b) 0 - 1

theorem inferenceCandidate_normal (row : HeadRow) (D H A i b : Nat)
    (s : PA196.Commands.Store) :
    executeCandidate (inferenceCandidate row D H A i b) s =
      .normal ⟨head6Consequent i (headFormula row D H A) b,(resetStore s).w,0,0⟩ := by
  apply (executeCandidate_normal_iff _ _ _).2
  change executeWord
    (Enumeration.word (Enumeration.encodeWord (.ax 0 0 0 :: head6ApplyWord row D H A i b) 0 - 1)) s = _
  rw [Enumeration.word_candidate]
  simpa only [Enumeration.residual, List.append_nil] using
    resetHead6ApplyWord_total row D H A i b s

/-- The fixed inference construction consumes the literal source and exact fresh counter. -/
theorem inferenceCandidate_steps (row : HeadRow) (D H A i b : Nat)
    (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 25 (inferenceCandidate row D H A i b) 0 0 s)
      (commandConfig 25 (inferenceCandidate row D H A i b+1) 0 0
        ⟨head6Consequent i (headFormula row D H A) b,(resetStore s).w,0,0⟩) :=
  candidate_normal_steps _ _ _ (inferenceCandidate_normal row D H A i b s)

end K214.Source.ProofWords
