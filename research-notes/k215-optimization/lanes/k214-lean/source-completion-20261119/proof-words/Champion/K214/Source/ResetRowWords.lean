module
public import Champion.K214.Source.NativeRowWords
public import Champion.K214.Source.FreshScheduler

/-! Uniform entry from an arbitrary store, with concrete source-scheduler consumers.
HeadRow indexes six literal stack rows; it is not a proof calculus. -/

@[expose] public section
namespace K214.Source.ProofWords
open M6.Source K214.Numeric PA196.Logic

inductive HeadRow where
  | h1 | h2 | h3 | h4 | h5 | h6

def headPosition : HeadRow → Nat
  | .h1 => 6
  | .h2 => 5
  | .h3 => 4
  | .h4 => 3
  | .h5 => 2
  | .h6 => 1

def headFormula (row : HeadRow) (D H A : Nat) : Nat :=
  match row with
  | .h1 => head1 D H
  | .h2 => head2 D A H
  | .h3 => head3 H D A
  | .h4 => head4 H D A
  | .h5 => nativeHead5 D H
  | .h6 => head6 D A H

def headWord (row : HeadRow) (D H A : Nat) : List Enumeration.Command :=
  select (headPosition row) D H A

theorem headWord_total (row : HeadRow) (D H A t w : Nat) :
    executeWord (headWord row D H A) ⟨t,w,0,0⟩ =
      .normal ⟨headFormula row D H A,w,0,0⟩ := by
  cases row with
  | h1 => exact select_head1 D H A t w
  | h2 => exact select_head2 D H A t w
  | h3 => exact select_head3 D H A t w
  | h4 => exact select_head4 D H A t w
  | h5 => exact select_head5 D H A t w
  | h6 => exact select_head6 D H A t w

def resetHeadWord (row : HeadRow) (D H A : Nat) : List Enumeration.Command :=
  reset ++ headWord row D H A

/-- No incoming store restriction; the reset's exact stack is preserved. -/
theorem resetHeadWord_total (row : HeadRow) (D H A : Nat) (s : PA196.Commands.Store) :
    executeWord (resetHeadWord row D H A) s =
      .normal ⟨headFormula row D H A,(resetStore s).w,0,0⟩ := by
  exact append_normal _ _ _ _ _ (reset_normal s)
    (headWord_total row D H A (resetStore s).t (resetStore s).w)

def resetRho8Word (a b c u : Nat) : List Enumeration.Command :=
  reset ++ selectRho8 a b c u

theorem resetRho8Word_total (a b c u : Nat) (s : PA196.Commands.Store) (hu : u ≤ a) :
    executeWord (resetRho8Word a b c u) s =
      .normal ⟨rho8 a b c u,(resetStore s).w,0,0⟩ := by
  exact append_normal _ _ _ _ _ (reset_normal s)
    (select_rho8 a b c u (resetStore s).t (resetStore s).w hu)

def resetGateWord (a b c : Nat) : List Enumeration.Command :=
  reset ++ selectGate a b c

theorem resetGateWord_total (a b c : Nat) (s : PA196.Commands.Store) :
    executeWord (resetGateWord a b c) s =
      .normal ⟨gateValue a b c,(resetStore s).w,0,0⟩ := by
  exact append_normal _ _ _ _ _ (reset_normal s)
    (select_gateValue a b c (resetStore s).t (resetStore s).w)

theorem resetGuardedGateWord_total (a b c : Nat) (s : PA196.Commands.Store)
    (hca : c ≠ a) (hcb : c ≠ b) :
    executeWord (resetGateWord a b c) s =
      .normal ⟨gateCode a b c,(resetStore s).w,0,0⟩ := by
  exact append_normal _ _ _ _ _ (reset_normal s)
    (select_guarded_gate a b c (resetStore s).t (resetStore s).w hca hcb)

def headCandidate (row : HeadRow) (D H A : Nat) : Nat :=
  Enumeration.encodeWord (resetHeadWord row D H A) 0 - 1

/-- The existing raw candidate decoder consumes this actual nonempty reset word. -/
theorem headCandidate_normal (row : HeadRow) (D H A : Nat) (s : PA196.Commands.Store) :
    executeCandidate (headCandidate row D H A) s =
      .normal ⟨headFormula row D H A,(resetStore s).w,0,0⟩ := by
  apply (executeCandidate_normal_iff _ _ _).2
  change executeWord
    (Enumeration.word (Enumeration.encodeWord (.ax 0 0 0 :: headWord row D H A) 0 - 1)) s = _
  rw [Enumeration.word_candidate]
  simpa only [Enumeration.residual, List.append_nil] using resetHeadWord_total row D H A s

/-- A concrete candidate consumes the literal source, increments its counter once,
and exhausts its residual at the clean physical command boundary. -/
theorem headCandidate_steps (row : HeadRow) (D H A : Nat) (s : PA196.Commands.Store) :
    ∃ m, 0 < m ∧ Steps Program.sites m
      (commandConfig 25 (headCandidate row D H A) 0 0 s)
      (commandConfig 25 (headCandidate row D H A+1) 0 0
        ⟨headFormula row D H A,(resetStore s).w,0,0⟩) :=
  candidate_normal_steps _ _ _ (headCandidate_normal row D H A s)

/-- The final detector is consumed after a concrete native row word. -/
theorem resetHeadWord_detector (row : HeadRow) (D H A : Nat) (s : PA196.Commands.Store) :
    executeWord (resetHeadWord row D H A ++ [.shift]) s =
      if headFormula row D H A=1 then .halted [] ⟨0,(resetStore s).w,0,0⟩
      else .normal ⟨0,(Cantor.decode (resetStore s).w).2,0,
        (Cantor.decode (resetStore s).w).1⟩ := by
  rw [executeWord_append, resetHeadWord_total]
  exact detector _ _

end K214.Source.ProofWords
