/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Legacy

/-!
# Native propositional and modal rules for alternating columns

Adapted from the propositional and modal proofs of CGB2Core at
ab67d842db2f8a93efec9419fcdcb9ed19f495df via Empty.lean. The native A16f
uses Peirce disjunction. The gate supplies seriality. Bottom is the halt target 1.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic

private theorem dec_cI (a b : Nat) : (cI a b - 4) / 4 = cPair a b ∧ (cI a b - 4) % 4 = 0 := by
  unfold cI; constructor <;> omega
private theorem dec_cQ (x a : Nat) : (cQ x a - 4) / 4 = cPair a x ∧ (cQ x a - 4) % 4 = 1 := by
  unfold cQ; constructor <;> omega
private theorem dec_cM (a b : Nat) : (cM a b - 4) / 4 = cPair a b ∧ (cM a b - 4) % 4 = 2 := by
  unfold cM; constructor <;> omega
private theorem dec_cE (a b : Nat) : (cE a b - 4) / 4 = cPair a b ∧ (cE a b - 4) % 4 = 3 := by
  unfold cE; constructor <;> omega

private theorem not_lt4_cI (a b : Nat) : ¬ cI a b < 4 := by unfold cI; omega
private theorem not_lt4_cQ (x a : Nat) : ¬ cQ x a < 4 := by unfold cQ; omega
private theorem not_lt4_cM (a b : Nat) : ¬ cM a b < 4 := by unfold cM; omega
private theorem not_lt4_cE (a b : Nat) : ¬ cE a b < 4 := by unfold cE; omega

/-- Pure-`{M'}` codes: no `E` tag, and atoms restricted to `0` (trivial theorem) and `cF = 1`. -/
def cPureMem (c : Nat) : Bool :=
  if _hc : c < 4 then natEq c 0 || natEq c 1
  else
    match (c - 4) % 4 with
    | 0 => cPureMem (cUnpair ((c - 4) / 4)).1 && cPureMem (cUnpair ((c - 4) / 4)).2
    | 1 => cPureMem (cUnpair ((c - 4) / 4)).1
    | 2 => true
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem cPureMem_cI (a b : Nat) : cPureMem (cI a b) = (cPureMem a && cPureMem b) := by
  rw [cPureMem, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cPureMem_cQ (x a : Nat) : cPureMem (cQ x a) = cPureMem a := by
  rw [cPureMem, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cPureMem_cM (a b : Nat) : cPureMem (cM a b) = true := by
  rw [cPureMem, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).2]

theorem cPureMem_cE (a b : Nat) : cPureMem (cE a b) = false := by
  rw [cPureMem, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).2]

theorem cPureMem_cF : cPureMem cF = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_zero : cPureMem 0 = true := by
  rw [cPureMem, dite_eq_left (by decide)]; rfl

theorem cPureMem_lt4 {c : Nat} (hc : c < 4) (hp : cPureMem c = true) : c = 0 ∨ c = 1 := by
  rw [cPureMem, dite_eq_left hc] at hp
  simp only [Bool.or_eq_true, natEq_eq_true] at hp
  exact hp

def cFree (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cFree v (cUnpair ((c - 4) / 4)).1 || cFree v (cUnpair ((c - 4) / 4)).2
    | 1 => if v = (cUnpair ((c - 4) / 4)).2 then false else cFree v (cUnpair ((c - 4) / 4)).1
    | _ => natEq v (cUnpair ((c - 4) / 4)).1 || natEq v (cUnpair ((c - 4) / 4)).2
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

theorem cFree_lt4 (v : Nat) {c : Nat} (hc : c < 4) : cFree v c = false := by
  rw [cFree, dite_eq_left hc]

theorem cFree_cI (v a b : Nat) : cFree v (cI a b) = (cFree v a || cFree v b) := by
  rw [cFree, dite_eq_right (not_lt4_cI a b)]
  simp [(dec_cI a b).1, (dec_cI a b).2]

theorem cFree_cQ (v x a : Nat) : cFree v (cQ x a) = (if v = x then false else cFree v a) := by
  rw [cFree, dite_eq_right (not_lt4_cQ x a)]
  simp [(dec_cQ x a).1, (dec_cQ x a).2]

theorem cFree_cM (v a b : Nat) : cFree v (cM a b) = (natEq v a || natEq v b) := by
  rw [cFree, dite_eq_right (not_lt4_cM a b)]
  simp [(dec_cM a b).1, (dec_cM a b).2]

theorem cFree_cE (v a b : Nat) : cFree v (cE a b) = (natEq v a || natEq v b) := by
  rw [cFree, dite_eq_right (not_lt4_cE a b)]
  simp [(dec_cE a b).1, (dec_cE a b).2]

theorem cFree_cF (v : Nat) : cFree v cF = false := cFree_lt4 v (by decide)

theorem cFree_of_le {v c : Nat} (h : c ≤ v) : cFree v c = false := by
  revert h
  refine code_rec (P := fun c => c ≤ v → cFree v c = false) ?_ ?_ ?_ ?_ ?_ c
  · intro c hc _; exact cFree_lt4 v hc
  · intro a b iha ihb h
    have ha := left_lt_cI a b; have hb := right_lt_cI a b
    rw [cFree_cI, iha (by omega), ihb (by omega)]; rfl
  · intro x a iha h
    have hx := right_lt_cQ x a; have ha := body_lt_cQ x a
    rw [cFree_cQ, ite_eq_right (by omega), iha (by omega)]
  · intro a b h
    have ha := left_lt_cM a b; have hb := right_lt_cM a b
    rw [cFree_cM, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl
  · intro a b h
    have ha := left_lt_cE a b; have hb := right_lt_cE a b
    rw [cFree_cE, natEq_false_of_ne (by omega), natEq_false_of_ne (by omega)]; rfl

/-! ## 3. Constructive Łukasiewicz Propositional & Context Engine -/

-- The 35-step condensed detachment derivation (`gb2_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem gb2_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    OldCGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  OldCGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem gb2_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI v0 v1) (left_le_cI _ _))) (gb2_luk1 v1 v3 v0 v2 h0)

private theorem gb2_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    OldCGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk2 v3 v1 v4 v2 v0 h0)

private theorem gb2_luk4 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  OldCGB2Proof.mp (gb2_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI v1 v2))
    (gb2_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem gb2_luk5 (v0 v1 v2 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  OldCGB2Proof.mp (gb2_luk4 0 v0 v1 v2) OldCGB2Proof.ax0

private theorem gb2_luk6 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI v0 v1)) (gb2_luk5 v1 v2 v0)

private theorem gb2_luk7 (v0 v1 v2 v3 v4 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI v0 (cI v1 v2))) (gb2_luk6 v3 v1 v2 v0)

private theorem gb2_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk7 v3 v2 v4 v1 v0)

private theorem gb2_luk9 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  OldCGB2Proof.mp (gb2_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (gb2_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem gb2_luk10 (v0 v1 v2 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  OldCGB2Proof.mp (gb2_luk9 0 v0 v1 v2) OldCGB2Proof.ax0

private theorem gb2_luk11 (v0 v1 v2 : Nat) :
    OldCGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  OldCGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (gb2_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk12 (v0 v1 v2 v3 v4 : Nat) :
    OldCGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  OldCGB2Proof.mp (gb2_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI v0 v1) (left_le_cI _ _)) (left_le_cI _ _)))
    (gb2_luk11 (cI v0 v1) v2 v3)

private theorem gb2_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI v0 v1)) (gb2_luk12 v1 v2 v3 v4 v0)

private theorem gb2_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (gb2_luk13 v5 v1 v2 v3 v4 v0)

private theorem gb2_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cI v0 (cI v1 v2))) (gb2_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem gb2_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    OldCGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  OldCGB2Proof.mp (gb2_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (gb2_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem gb2_luk17 (v0 v1 v2 v3 v4 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  OldCGB2Proof.mp (gb2_luk16 0 v0 v1 v2 v3 v4) OldCGB2Proof.ax0

private theorem gb2_luk18 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  OldCGB2Proof.mp (gb2_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (gb2_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk19 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  OldCGB2Proof.mp (gb2_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (gb2_luk11 (cI v0 v3) v2 v1)

private theorem gb2_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    OldCGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  OldCGB2Proof.mp (gb2_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (gb2_luk1 v0 v1 v2 v4 h0)

private theorem gb2_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  OldCGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI (cI v0 v1) (cI v2 v1))) (gb2_luk20 v1 v3 v0 v4 v2 h0)

private theorem gb2_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    OldCGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  OldCGB2Proof.mp (gb2_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (gb2_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem gb2_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  OldCGB2Proof.mp (gb2_luk22 0 v0 v1 v2 v3 v4 h0 h1) OldCGB2Proof.ax0

private theorem gb2_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  OldCGB2Proof.mp (gb2_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (gb2_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem gb2_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  OldCGB2Proof.mp (gb2_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (gb2_luk18 v3 (cI v0 v1) v0 v1)

private theorem gb2_luk26 (v0 v1 : Nat) : OldCGB2Proof (cI v0 (cI v1 v1)) :=
  OldCGB2Proof.mp (gb2_luk6 (cI v1 0) v1 v1 v0) (gb2_luk5 v1 0 v1)

theorem gb2_cId (a : Nat) : OldCGB2Proof (cI a a) :=
  OldCGB2Proof.mp (gb2_luk26 0 a) OldCGB2Proof.ax0

private theorem gb2_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    OldCGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  OldCGB2Proof.mp (gb2_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (gb2_cId (cI (cI v2 v0) v0))

private theorem gb2_luk29 (v0 v1 : Nat) : OldCGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  OldCGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (gb2_luk28 v1 0 v0 (Nat.zero_le _))

private theorem gb2_luk30 (v0 v1 v2 : Nat) : OldCGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  OldCGB2Proof.mp (gb2_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (gb2_luk29 (cI v0 v2) v1)

private theorem gb2_luk31 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  OldCGB2Proof.mp (gb2_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (gb2_luk30 v0 v1 v3)

private theorem gb2_luk32 (v0 v1 v2 v3 : Nat) :
    OldCGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  OldCGB2Proof.mp (gb2_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (gb2_luk31 v0 v2 v3 v1)

theorem gb2_cB (a b c : Nat) : OldCGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  OldCGB2Proof.mp (gb2_luk32 a c b (cI (cI b c) (cI a c))) (gb2_luk25 a c b b (Nat.le_refl _))

theorem gb2_cPeirce (a b : Nat) : OldCGB2Proof (cI (cI (cI a b) a) a) :=
  OldCGB2Proof.mp (gb2_luk30 a a b) (gb2_cId a)

theorem gb2_cK (a b : Nat) : OldCGB2Proof (cI a (cI b a)) :=
  OldCGB2Proof.mp (gb2_luk10 (cI 0 b) a (cI b a)) (gb2_luk10 0 b a)

theorem gb2_cComp {a b c : Nat} (hab : OldCGB2Proof (cI a b)) (hbc : OldCGB2Proof (cI b c)) :
    OldCGB2Proof (cI a c) :=
  OldCGB2Proof.mp (OldCGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : OldCGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  gb2_cComp (gb2_cB a (cI b c) c) (OldCGB2Proof.mp (gb2_cB b (cI (cI b c) c) (cI a c)) (gb2_luk29 b c))

theorem gb2_cB' (a b c : Nat) : OldCGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  OldCGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : OldCGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  gb2_cComp (OldCGB2Proof.mp
    (gb2_cB (cI (cI a b) a) a (cI a b)) (gb2_cPeirce a b)) (gb2_cPeirce (cI a b) a)

theorem gb2_cS (a b c : Nat) : OldCGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  gb2_cComp
    (OldCGB2Proof.mp (gb2_cB' a (cI b c) (cI (cI a b) (cI a c))) (gb2_cB' a b c))
    (gb2_cComp (gb2_cSwap a (cI a b) (cI a c))
      (OldCGB2Proof.mp (gb2_cB' (cI a b) (cI a (cI a c)) (cI a c)) (gb2_cContr a c)))

/-- Explosion from A16f by taking D to be a theorem. -/
theorem gb2_cExFalso (x : Nat) : OldCGB2Proof (cI cF x) := by
  let T := cI cF cF
  have h1 : OldCGB2Proof (cI (cI (cQ 0 x) T) T) := OldCGB2Proof.mp (gb2_cK T _) (gb2_cId cF)
  have h2 : OldCGB2Proof (cI (cI (cQ 0 T) cF) x) :=
    OldCGB2Proof.mp (OldCGB2Proof.axA16 x T 0) (OldCGB2Proof.gen 0 h1)
  exact gb2_cComp (gb2_cK cF (cQ 0 T)) h2

theorem cgb2Inconsistent_of_cF (h : OldCGB2Proof cF) : OldCGB2Inconsistent := h

theorem gb2_cDne (x : Nat) : OldCGB2Proof (cI (cI (cI x cF) cF) x) :=
  gb2_cComp (OldCGB2Proof.mp (gb2_cB' (cI x cF) cF x) (gb2_cExFalso x)) (gb2_cPeirce x cF)

abbrev cGB2ProvL (L : List Nat) (φ : Nat) : Prop := OldCGB2Proof (cImpList L φ)

theorem cGB2ProvL_of_proof {L : List Nat} {φ : Nat} (h : OldCGB2Proof φ) : cGB2ProvL L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact OldCGB2Proof.mp (gb2_cK _ a) ih

theorem cGB2ProvL_head (a : Nat) (L : List Nat) : cGB2ProvL (a :: L) a := by
  induction L with
  | nil => exact gb2_cId a
  | cons b L ih => exact OldCGB2Proof.mp (gb2_cSwap b a (cImpList L a)) (OldCGB2Proof.mp (gb2_cK _ b) ih)

theorem cGB2ProvL_tail {a : Nat} {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (a :: L) φ :=
  OldCGB2Proof.mp (gb2_cK _ a) h

theorem cGB2ProvL_mem {L : List Nat} {φ : Nat} (h : φ ∈ L) : cGB2ProvL L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cGB2ProvL_head φ L
    | tail _ hmem => exact cGB2ProvL_tail (ih hmem)

private theorem cGB2ImpList_mp (L : List Nat) (a b : Nat) :
    OldCGB2Proof (cI (cImpList L (cI a b)) (cI (cImpList L a) (cImpList L b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons y L ih =>
    exact gb2_cComp (OldCGB2Proof.mp (gb2_cB' y _ _) ih) (gb2_cS y (cImpList L a) (cImpList L b))

theorem cGB2ProvL_mp {L : List Nat} {a b : Nat} (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L a) :
    cGB2ProvL L b :=
  OldCGB2Proof.mp (OldCGB2Proof.mp (cGB2ImpList_mp L a b) h1) h2

private theorem cGB2ImpList_push_in (a : Nat) (L : List Nat) (b : Nat) :
    OldCGB2Proof (cI (cI a (cImpList L b)) (cImpList L (cI a b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons x L ih => exact gb2_cComp (gb2_cSwap a x (cImpList L b)) (OldCGB2Proof.mp (gb2_cB' x _ _) ih)

theorem cGB2ProvL_imp_intro {L : List Nat} {a b : Nat} (h : cGB2ProvL (a :: L) b) :
    cGB2ProvL L (cI a b) :=
  OldCGB2Proof.mp (cGB2ImpList_push_in a L b) h

theorem cGB2ProvL_imp_elim {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cI a b)) :
    cGB2ProvL (a :: L) b :=
  cGB2ProvL_mp (cGB2ProvL_tail h) (cGB2ProvL_head a L)

theorem cGB2ProvL_mono {L₁ L₂ : List Nat} {φ : Nat} (hsub : ∀ x ∈ L₁, x ∈ L₂) (h : cGB2ProvL L₁ φ) :
    cGB2ProvL L₂ φ := by
  induction L₁ generalizing φ with
  | nil => exact cGB2ProvL_of_proof h
  | cons a L₁ ih =>
    have h1 : cGB2ProvL L₂ (cI a φ) :=
      ih (fun x hx => hsub x (List.Mem.tail a hx)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp h1 (cGB2ProvL_mem (hsub a (List.Mem.head _)))


/-- Double-negation introduction `x → ¬¬x`. -/
theorem gb2_cDni (x : Nat) : OldCGB2Proof (cI x (cI (cI x cF) cF)) := gb2_luk29 x cF

/-! ## A16f yields B, RM and K. The alternating axiom gives diagonal A5f, then T on pure syntax via the gate. -/

theorem gb2_cPeirceOr {x y : Nat} (h : OldCGB2Proof (cI (cI x cF) y)) :
    OldCGB2Proof (cI (cI x y) y) :=
  gb2_cComp (gb2_cB x y cF)
    (gb2_cComp (OldCGB2Proof.mp (gb2_cB' (cI y cF) (cI x cF) y) h) (gb2_cPeirce y cF))

theorem gb2_OldcAxA16pre (a d h : Nat) :
    OldCGB2Proof (cI (cQ d (cI (cI (cQ d a) h) h)) (cI (cI (cQ d h) cF) a)) :=
  OldCGB2Proof.axA16 a h d

theorem gb2_cAxA6 (d h : Nat) : OldCGB2Proof (cI (cI (cQ d (cI (cQ d h) cF)) cF) h) :=
  OldCGB2Proof.mp (gb2_OldcAxA16pre h d (cI (cQ d h) cF)) (OldCGB2Proof.gen d (gb2_cPeirceOr (x := cQ d h) (y := cI (cQ d h) cF) (gb2_cId _)))

theorem gb2_cRM (d X Y : Nat) (hXY : OldCGB2Proof (cI X Y)) : OldCGB2Proof (cI (cQ d X) (cQ d Y)) := by
  let arg := cI (cQ d X) cF
  have hst1 : OldCGB2Proof (cI (cI (cQ d arg) cF) Y) := gb2_cComp (gb2_cAxA6 d X) hXY
  have hcontra : OldCGB2Proof (cI (cI (cQ d Y) cF) arg) :=
    OldCGB2Proof.mp (gb2_OldcAxA16pre arg d Y) (OldCGB2Proof.gen d (gb2_cPeirceOr hst1))
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ d Y)))
    (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcontra) (cGB2ProvL_head _ _))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem gb2_cAxA1 (a d h : Nat) : OldCGB2Proof (cI (cQ d a) (cI (cQ d (cI a h)) (cQ d h))) := by
  let arg := cI (cQ d a) (cI (cQ d (cI a h)) cF)
  have ht1 : OldCGB2Proof (cI (cI a cF) (cQ d (cI (cQ d a) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d a)) (cGB2ProvL_head _ _))
  have hrm1 : OldCGB2Proof (cI (cQ d (cI (cQ d a) cF)) (cQ d arg)) := by
    refine gb2_cRM d (cI (cQ d a) cF) arg ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (a := cQ d a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 : OldCGB2Proof (cI (cI a cF) (cQ d arg)) := gb2_cComp ht1 hrm1
  have ht3 : OldCGB2Proof (cI (cI (cI a h) cF) (cQ d (cI (cQ d (cI a h)) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d (cI a h))) (cGB2ProvL_head _ _))
  have hrm2 : OldCGB2Proof (cI (cQ d (cI (cQ d (cI a h)) cF)) (cQ d arg)) :=
    gb2_cRM d (cI (cQ d (cI a h)) cF) arg (gb2_cK (cI (cQ d (cI a h)) cF) (cQ d a))
  have hbr2 : OldCGB2Proof (cI (cI (cI a h) cF) (cQ d arg)) := gb2_cComp ht3 hrm2
  have hant : OldCGB2Proof (cI (cI (cQ d arg) cF) h) := by
    refine @cGB2ProvL_imp_intro [] _ _ ?_
    have ha : cGB2ProvL [cI (cQ d arg) cF] a :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr1) (cGB2ProvL_head _ _))))
    have hah : cGB2ProvL [cI (cQ d arg) cF] (cI a h) :=
      cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cI a h)))
        (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
          (cGB2ProvL_mp (cGB2ProvL_of_proof hbr2) (cGB2ProvL_head _ _))))
    exact cGB2ProvL_mp hah ha
  have hr0 : OldCGB2Proof (cI (cI (cQ d h) cF) arg) :=
    OldCGB2Proof.mp (gb2_OldcAxA16pre arg d h) (OldCGB2Proof.gen d (gb2_cPeirceOr hant))
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cDne (cQ d h)))
    (cGB2ProvL_imp_intro ?_)))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hr0) (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem cGB2ProvL_gen_list (d : Nat) {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (L.map (cQ d)) (cQ d φ) := by
  induction L generalizing φ with
  | nil => exact OldCGB2Proof.gen d h
  | cons a _ ih =>
    have h1 := ih (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_imp_elim
      (cGB2ProvL_mp (cGB2ProvL_of_proof (OldCGB2Proof.mp (gb2_cSwap (cQ d a) (cQ d (cI a φ)) (cQ d φ))
        (gb2_cAxA1 a d φ))) h1)

/-- Discharge a `cQ v`-mapped context whose members are all vacuous in `v`. -/
theorem cGB2ProvL_discharge (v : Nat) : ∀ (L : List Nat) (ψ : Nat),
    (∀ c ∈ L, OldCGB2Proof (cI c (cQ v c))) → cGB2ProvL (L.map (cQ v)) ψ → cGB2ProvL L ψ
  | [], _, _, h => h
  | a :: L, ψ, hL, h => by
    have h1 : cGB2ProvL L (cI (cQ v a) ψ) :=
      cGB2ProvL_discharge v L _ (fun c hc => hL c (List.Mem.tail _ hc)) (cGB2ProvL_imp_intro h)
    exact cGB2ProvL_mp (cGB2ProvL_tail h1)
      (cGB2ProvL_mp (cGB2ProvL_of_proof (hL a (List.Mem.head _))) (cGB2ProvL_head a L))

/-- Generalization over a context that is vacuous in the generalized variable. -/
theorem cGB2ProvL_gen_vac (v : Nat) {L : List Nat} {φ : Nat}
    (hL : ∀ c ∈ L, OldCGB2Proof (cI c (cQ v c))) (h : cGB2ProvL L φ) : cGB2ProvL L (cQ v φ) :=
  cGB2ProvL_discharge v L _ hL (cGB2ProvL_gen_list v h)

theorem gb2_cDomainD (x : Nat) : OldCGB2Proof (cI (cQ x cF) cF) := by
  let y := x + 1
  let b := cI (OldcUpper x y y) (cI (OldcLower x y y) (cI (OldcPoint x y y) cF))
  have hg := gb2_cComp (gb2_cK (OldcCoreQ x y y) (OldcVMQ x y y))
    (OldCGB2Proof.axG x y y (by unfold y; omega) (by unfold y; omega))
  exact gb2_cComp (gb2_cRM x cF b (gb2_cExFalso b)) hg

theorem gb2_cSerial (x a : Nat) :
    OldCGB2Proof (cI (cQ x a) (cI (cQ x (cI a cF)) cF)) :=
  gb2_cComp (gb2_cAxA1 a x cF)
    (OldCGB2Proof.mp (gb2_cB' (cQ x (cI a cF)) (cQ x cF) cF) (gb2_cDomainD x))

theorem gb2_cTwo (x a : Nat) : OldCGB2Proof (cI (cQ x (cQ x a)) a) :=
  gb2_cComp (gb2_cSerial x (cQ x a)) (gb2_cAxA6 x a)

/-! ### Deriving the diagonal interchange from the alternating axiom

Write H for the box at z and B for the box at v. The literal axiom gives
BH → HBH. Symmetry reverses the antecedent. This argument works on
arbitrary raw codes, before either T or Four has been proved. -/

private theorem gb2_cSymNeg (v a : Nat) :
    OldCGB2Proof (cI (cI a cF) (cQ v (cI (cQ v a) cF))) :=
  gb2_cComp (OldCGB2Proof.mp (gb2_cB _ _ cF) (gb2_cAxA6 v a))
    (gb2_cDne (cQ v (cI (cQ v a) cF)))

/-- Move one box from the consequent to the negated antecedent by symmetry. -/
private theorem gb2_cFlipQ {v x y : Nat}
    (h : OldCGB2Proof (cI (cI x cF) (cQ v y))) :
    OldCGB2Proof (cI (cI (cQ v x) cF) y) := by
  have hn := gb2_cComp (OldCGB2Proof.mp (gb2_cB _ _ cF) h) (gb2_cDne x)
  have ht := gb2_cComp (gb2_cSymNeg v y) (gb2_cRM v _ _ hn)
  exact gb2_cComp (OldCGB2Proof.mp (gb2_cB _ _ cF) ht) (gb2_cDne y)

private theorem gb2_cAlternating (z v a : Nat) :
    OldCGB2Proof (cI (cQ z (cQ v a)) (cQ z (cQ v (cQ z a)))) := by
  -- ¬a → B ¬Ba → BH ¬HBa → HBH ¬HBa.
  have h₁ := gb2_cComp (gb2_cSymNeg v a) (gb2_cRM v _ _ (gb2_cSymNeg z (cQ v a)))
  have h₂ := gb2_cComp h₁ (OldCGB2Proof.axA5' z v (cI (cQ z (cQ v a)) cF))
  have h₃ := gb2_cFlipQ (gb2_cFlipQ (gb2_cFlipQ h₂))
  exact gb2_cComp (gb2_cDni (cQ z (cQ v a)))
    (gb2_cComp (OldCGB2Proof.mp (gb2_cB _ _ cF) h₃) (gb2_cDne (cQ z (cQ v (cQ z a)))))

private theorem gb2_cAltExchange (v z a : Nat) :
    OldCGB2Proof (cI (cQ z (cQ v a)) (cQ v (cQ z a))) :=
  -- HB → HBH → HHBH → BH.
  gb2_cComp (gb2_cAlternating z v a)
    (gb2_cComp (gb2_cRM z _ _ (OldCGB2Proof.axA5' z v a))
      (gb2_cTwo z (cQ v (cQ z a))))

/-- The exact PA157 axiom, with the PA157 argument order. -/
theorem gb2_cA5f (v a z : Nat) :
    OldCGB2Proof (cI (cQ z (cQ v a)) (cQ v (cQ z (cQ z a)))) :=
  gb2_cComp (gb2_cAlternating z v a) (gb2_cAltExchange v z (cQ z a))

theorem gb2_cCollapse (x a : Nat) : OldCGB2Proof (cI (cQ x (cQ x a)) (cQ x a)) :=
  gb2_cComp (gb2_cA5f x a x) (gb2_cTwo x (cQ x a))

theorem gb2_cExchange (v z a : Nat) :
    OldCGB2Proof (cI (cQ z (cQ v a)) (cQ v (cQ z a))) :=
  gb2_cComp (gb2_cA5f v a z) (gb2_cRM v _ _ (gb2_cCollapse z a))

/-! ### 4.2 Conjunction combinators (`cAnd a b := ¬(a → ¬b)`) -/

def cAnd (a b : Nat) : Nat := cI (cI a (cI b cF)) cF
def cIff (a b : Nat) : Nat := cAnd (cI a b) (cI b a)

theorem gb2_cAnd_intro {L : List Nat} {a b : Nat}
    (ha : cGB2ProvL L a) (hb : cGB2ProvL L b) : cGB2ProvL L (cAnd a b) :=
  cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_head _ _) (cGB2ProvL_tail ha))
    (cGB2ProvL_tail hb))

theorem gb2_cAnd_left {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L a :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExFalso (cI b cF)))
        (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head _ _))))))

theorem gb2_cAnd_right {L : List Nat} {a b : Nat} (h : cGB2ProvL L (cAnd a b)) : cGB2ProvL L b :=
  cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne b))
    (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_tail h)
      (cGB2ProvL_imp_intro (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))))))

theorem gb2_cAnd_elimL (a b : Nat) : OldCGB2Proof (cI (cAnd a b) a) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) a (gb2_cAnd_left (b := b) (cGB2ProvL_head (cAnd a b) []))

theorem gb2_cAnd_elimR (a b : Nat) : OldCGB2Proof (cI (cAnd a b) b) :=
  @cGB2ProvL_imp_intro [] (cAnd a b) b (gb2_cAnd_right (a := a) (cGB2ProvL_head (cAnd a b) []))

theorem gb2_cAnd_intro2 (a b : Nat) : OldCGB2Proof (cI a (cI b (cAnd a b))) :=
  @cGB2ProvL_imp_intro [] a _ (cGB2ProvL_imp_intro (gb2_cAnd_intro
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _))) (cGB2ProvL_head b [a])))

theorem gb2_cVM (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    OldCGB2Proof (cI (cM d h) (cQ a (cM d h))) := by
  let VM := OldcVMQ a d h
  let R := OldcCoreQ a d h
  have hG : OldCGB2Proof (cI (cI VM R) cF) := OldCGB2Proof.axG a d h had hah
  have h1 : OldCGB2Proof (cI (cI VM cF) (cI VM R)) := OldCGB2Proof.mp (gb2_cB' VM cF R) (gb2_cExFalso R)
  exact OldCGB2Proof.mp (gb2_cDne VM) (gb2_cComp h1 hG)

theorem gb2_cHull (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    OldCGB2Proof (cI (OldcCoreQ a d h) cF) :=
  gb2_cComp (gb2_cK (OldcCoreQ a d h) (OldcVMQ a d h)) (OldCGB2Proof.axG a d h had hah)

/-! ### 4.4 Vacuous quantification for pure-`{M'}` codes -/

theorem gb2_cImp_vacQuant (v a b : Nat)
    (ha : OldCGB2Proof (cI a (cQ v a))) (hb : OldCGB2Proof (cI b (cQ v b))) :
    OldCGB2Proof (cI (cI a b) (cQ v (cI a b))) := by
  have hb_to : OldCGB2Proof (cI b (cQ v (cI a b))) :=
    gb2_cComp hb (gb2_cRM v b (cI a b) (gb2_cK b a))
  have hna_to : OldCGB2Proof (cI (cI a cF) (cQ v (cI a b))) := by
    have h1 := gb2_cComp (OldCGB2Proof.mp (gb2_cB _ a cF) (gb2_cAxA6 v a))
      (gb2_cDne (cQ v (cI (cQ v a) cF)))
    have h2 := gb2_cComp (OldCGB2Proof.mp (gb2_cB a (cQ v a) cF) ha)
      (OldCGB2Proof.mp (gb2_cB' a cF b) (gb2_cExFalso b))
    exact gb2_cComp h1 (gb2_cRM v (cI (cQ v a) cF) (cI a b) h2)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ v (cI a b))))
    (cGB2ProvL_imp_intro ?_))
  have hnb : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] (cI b cF) :=
    cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof hb_to) (cGB2ProvL_head b _)))
  have ha' : cGB2ProvL [cI (cQ v (cI a b)) cF, cI a b] a :=
    cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a))
      (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
        (cGB2ProvL_mp (cGB2ProvL_of_proof hna_to) (cGB2ProvL_head _ _))))
  exact cGB2ProvL_mp hnb (cGB2ProvL_mp (a := a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    ha')

/-- This induction only considers labels strictly above the entire syntax.
    No invocation of Four or T has occurred yet. -/
theorem gb2_cAbsent (v : Nat) :
    ∀ φ : Nat, cPureMem φ = true → φ < v → OldCGB2Proof (cI φ (cQ v φ)) := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp _
    rcases cPureMem_lt4 hc hp with rfl | rfl
    · exact OldCGB2Proof.mp (gb2_cK (cQ v 0) 0) (OldCGB2Proof.gen v OldCGB2Proof.ax0)
    · exact gb2_cExFalso _
  · intro a b iha ihb hp hv
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    exact gb2_cImp_vacQuant v a b (iha hp.1 (Nat.lt_trans (left_lt_cI a b) hv))
      (ihb hp.2 (Nat.lt_trans (right_lt_cI a b) hv))
  · intro z a iha hp hv
    rw [cPureMem_cQ] at hp
    exact gb2_cComp (gb2_cRM z a (cQ v a) (iha hp (Nat.lt_trans (body_lt_cQ z a) hv)))
      (gb2_cExchange v z a)
  · intro a b _ hv
    exact gb2_cVM v a b (Nat.ne_of_gt (Nat.lt_trans (left_lt_cM a b) hv))
      (Nat.ne_of_gt (Nat.lt_trans (right_lt_cM a b) hv))
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem gb2_cAbsentT (v φ : Nat) (hp : cPureMem φ = true) (hv : φ < v) :
    OldCGB2Proof (cI (cQ v φ) φ) := by
  have hneg := gb2_cImp_vacQuant v φ cF (gb2_cAbsent v φ hp hv) (gb2_cExFalso _)
  exact gb2_cComp (gb2_cSerial v φ)
    (gb2_cComp (OldCGB2Proof.mp (gb2_cB _ _ cF) hneg) (gb2_cDne φ))

theorem gb2_cFour (x a : Nat) (hp : cPureMem a = true) :
    OldCGB2Proof (cI (cQ x a) (cQ x (cQ x a))) := by
  let t := cQ x (cQ x a)
  let v := t + 1
  have hv : t < v := Nat.lt_succ_self _
  have ha := Nat.lt_trans (body_lt_cQ x a) (Nat.lt_trans (body_lt_cQ x (cQ x a)) hv)
  have ht : cPureMem t = true := by unfold t; rw [cPureMem_cQ, cPureMem_cQ, hp]
  exact gb2_cComp (gb2_cRM x _ _ (gb2_cAbsent v a hp ha))
    (gb2_cComp (gb2_cA5f v a x) (gb2_cAbsentT v t ht hv))

theorem gb2_cT (x a : Nat) (hp : cPureMem a = true) : OldCGB2Proof (cI (cQ x a) a) :=
  gb2_cComp (gb2_cFour x a hp) (gb2_cTwo x a)

theorem gb2_cVacQuant (v : Nat) :
    ∀ φ : Nat, cPureMem φ = true → cFree v φ = false → OldCGB2Proof (cI φ (cQ v φ)) := by
  refine code_rec ?_ ?_ ?_ ?_ ?_
  · intro c hc hp _
    rcases cPureMem_lt4 hc hp with rfl | rfl
    · exact OldCGB2Proof.mp (gb2_cK (cQ v 0) 0) (OldCGB2Proof.gen v OldCGB2Proof.ax0)
    · exact gb2_cExFalso _
  · intro a b iha ihb hp hv
    rw [cPureMem_cI, Bool.and_eq_true] at hp
    rw [cFree_cI, Bool.or_eq_false_iff] at hv
    exact gb2_cImp_vacQuant v a b (iha hp.1 hv.1) (ihb hp.2 hv.2)
  · intro z a iha hp hv
    rw [cPureMem_cQ] at hp
    by_cases h : v = z
    · subst z
      exact gb2_cFour v a hp
    · rw [cFree_cQ, ite_eq_right h] at hv
      exact gb2_cComp (gb2_cRM z a (cQ v a) (iha hp hv)) (gb2_cExchange v z a)
  · intro a b _ hv
    rw [cFree_cM, Bool.or_eq_false_iff, natEq_eq_false, natEq_eq_false] at hv
    exact gb2_cVM v a b hv.1 hv.2
  · intro a b hp; rw [cPureMem_cE] at hp; cases hp

theorem gb2_cVacQuant_neg (v ψ : Nat) (hp : cPureMem ψ = true) (hv : cFree v ψ = false) :
    OldCGB2Proof (cI (cI ψ cF) (cQ v (cI ψ cF))) :=
  gb2_cImp_vacQuant v ψ cF (gb2_cVacQuant v ψ hp hv) (gb2_cExFalso (cQ v cF))

/-- Positive membership `p ∈ q` as the code `¬M'(q, p)`. -/
def cMt (p q : Nat) : Nat := cI (cM q p) cF

theorem cPureMem_cMt (p q : Nat) : cPureMem (cMt p q) = true := by
  rw [cMt, cPureMem_cI, cPureMem_cM, cPureMem_cF]; rfl

theorem cFree_cMt (v p q : Nat) : cFree v (cMt p q) = (natEq v q || natEq v p) := by
  rw [cMt, cFree_cI, cFree_cM, cFree_cF, Bool.or_false]

/-- Contraposition `(a → b) → (¬b → ¬a)`. -/
theorem gb2_cContra (a b : Nat) : OldCGB2Proof (cI (cI a b) (cI (cI b cF) (cI a cF))) := gb2_cB a b cF

/-- Contraposition of negations `(¬a → ¬b) → (b → a)`. -/
theorem gb2_cContraN (a b : Nat) : OldCGB2Proof (cI (cI (cI a cF) (cI b cF)) (cI b a)) := by
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne a)) (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))
    (cGB2ProvL_head _ _)) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem gb2_cImpCongr {a a' b b' : Nat} (ha : OldCGB2Proof (cI a' a)) (hb : OldCGB2Proof
    (cI b b')) :
    OldCGB2Proof (cI (cI a b) (cI a' b')) :=
  gb2_cComp (OldCGB2Proof.mp (gb2_cB a' a b) ha) (OldCGB2Proof.mp (gb2_cB' a' b b') hb)

theorem gb2_cNegCongr {a b : Nat} (h : OldCGB2Proof (cI a b)) :
    OldCGB2Proof (cI (cI b cF) (cI a cF)) :=
  OldCGB2Proof.mp (gb2_cContra a b) h

/-! ## Dual rules and the exact selection consequence of the gate -/

def cEx (v a : Nat) : Nat := cI (cQ v (cI a cF)) cF

theorem cFree_cEx (v x a : Nat) : cFree v (cEx x a) = (if v = x then false else cFree v a) := by
  simp only [cEx, cFree_cI, cFree_cQ, cFree_cF, Bool.or_false]

theorem cPureMem_cEx (x a : Nat) : cPureMem (cEx x a) = cPureMem a := by
  simp only [cEx, cPureMem_cI, cPureMem_cQ, cPureMem_cF, Bool.and_true]

theorem gb2_cExI (x a : Nat) (hp : cPureMem a = true) : OldCGB2Proof (cI a (cEx x a)) :=
  gb2_cComp (gb2_cDni a) (gb2_cNegCongr (gb2_cT x (cI a cF) (by rw [cPureMem_cI, hp, cPureMem_cF]; rfl)))

theorem gb2_cExRM (x : Nat) {a b : Nat} (h : OldCGB2Proof (cI a b)) :
    OldCGB2Proof (cI (cEx x a) (cEx x b)) :=
  gb2_cNegCongr (gb2_cRM x _ _ (gb2_cNegCongr h))

theorem cGB2ProvL_qmp {L : List Nat} {x a b : Nat}
    (h1 : cGB2ProvL L (cQ x (cI a b))) (h2 : cGB2ProvL L (cQ x a)) :
    cGB2ProvL L (cQ x b) :=
  cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA1 a x b)) h2) h1

theorem cGB2ProvL_exE {L : List Nat} {x a b : Nat}
    (hL : ∀ c ∈ L, OldCGB2Proof (cI c (cQ x c)))
    (hv : OldCGB2Proof (cI (cI b cF) (cQ x (cI b cF))))
    (hex : cGB2ProvL L (cEx x a)) (hd : cGB2ProvL (a :: L) b) :
    cGB2ProvL L b := by
  have hn : cGB2ProvL L (cQ x (cI (cI b cF) (cI a cF))) :=
    cGB2ProvL_gen_vac x hL (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cContra a b))
      (cGB2ProvL_imp_intro hd))
  refine cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne b)) (cGB2ProvL_imp_intro ?_)
  exact cGB2ProvL_mp (cGB2ProvL_tail hex) (cGB2ProvL_qmp (cGB2ProvL_tail hn)
    (cGB2ProvL_mp (cGB2ProvL_of_proof hv) (cGB2ProvL_head _ _)))

/-- Selection with a row predicate lo for the lower and pointed clauses, and hi for the upper. -/
def cSelection (a d h lo hi : Nat) : Nat :=
  cAnd (cQ h (cI (cAnd (cMt h d) lo) (cMt h a)))
    (cAnd (cQ h (cI (cMt h a) hi)) (cI lo (cMt h a)))

theorem gb2_OldcPoint (a d h lo : Nat) (hl : OldCGB2Proof (cI lo (cI d cF))) :
    OldCGB2Proof (cI (OldcPoint a d h) (cI lo (cMt h a))) :=
  gb2_cComp (gb2_cContra (cM a h) d) (OldCGB2Proof.mp (gb2_cB _ _ _) hl)

theorem gb2_OldcLower (a d h lo : Nat) (hl : OldCGB2Proof (cI lo (cI d cF))) :
    OldCGB2Proof (cI (OldcLower a d h) (cQ h (cI (cAnd (cMt h d) lo) (cMt h a)))) := by
  refine gb2_cRM h _ _ ?_
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro ?_)
  let P := OldcPoint a d h
  let M := cM d h
  let B := cI (cI P cF) M
  have hcon := cGB2ProvL_head (cAnd (cMt h d) lo) [B]
  have hr : OldCGB2Proof (cI B (cI (cMt h d) P)) :=
    gb2_cComp (gb2_cContra (cI P cF) M) (OldCGB2Proof.mp (gb2_cB' _ _ _) (gb2_cDne P))
  have hp := cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hr)
    (cGB2ProvL_tail (cGB2ProvL_head B []))) (gb2_cAnd_left hcon)
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_OldcPoint a d h lo hl)) hp)
    (gb2_cAnd_right hcon)

theorem gb2_OldcUpper (a d h hi : Nat) (hu : OldCGB2Proof (cI (cI (cQ a d) cF) hi)) :
    OldCGB2Proof (cI (OldcUpper a d h) (cQ h (cI (cMt h a) hi))) :=
  gb2_cRM h _ _ (gb2_cComp (gb2_cContra (cQ a d) (cM a h))
    (OldCGB2Proof.mp (gb2_cB' _ _ _) hu))

theorem gb2_cSelection (a d h lo hi : Nat) (had : a ≠ d) (hah : a ≠ h)
    (hl : OldCGB2Proof (cI lo (cI d cF))) (hu : OldCGB2Proof (cI (cI (cQ a d) cF) hi)) :
    OldCGB2Proof (cEx a (cSelection a d h lo hi)) := by
  let S := cSelection a d h lo hi
  let U := OldcUpper a d h
  let R := OldcPoint a d h
  let L := OldcLower a d h
  refine gb2_cComp (gb2_cRM a _ _ ?_) (gb2_cHull a d h had hah)
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro
    (cGB2ProvL_imp_intro ?_)))
  have hp : cGB2ProvL [R,L,U,cI S cF] R := cGB2ProvL_head R _
  have hq : cGB2ProvL [R,L,U,cI S cF] U :=
    cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hs : cGB2ProvL [R,L,U,cI S cF] S :=
    gb2_cAnd_intro
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_OldcLower a d h lo hl)) (cGB2ProvL_tail (cGB2ProvL_head L _)))
      (gb2_cAnd_intro (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_OldcUpper a d h hi hu)) hq)
        (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_OldcPoint a d h lo hl)) hp))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _))))) hs

/-- The masked selection axiom (S) with no restriction on free occurrences in d. -/
theorem gb2_cSelect (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) :
    OldCGB2Proof (cEx a (cSelection a d h (cI d cF) (cEx a (cI d cF)))) :=
  gb2_cSelection a d h _ _ had hah (gb2_cId _) (gb2_cNegCongr (gb2_cRM a _ _ (gb2_cDne d)))

def cPad (N B : Nat) : Nat := cI (cQ N 0) (cI B cF)

theorem cPad_gt (N B : Nat) : N < cPad N B :=
  Nat.lt_trans (right_lt_cQ N 0) (left_lt_cI _ _)

theorem gb2_cPad_neg (N B : Nat) : OldCGB2Proof (cI B (cI (cPad N B) cF)) := by
  have hi : OldCGB2Proof (cI (cPad N B) (cI B cF)) :=
    OldCGB2Proof.mp (gb2_luk29 (cQ N 0) (cI B cF)) (OldCGB2Proof.gen N OldCGB2Proof.ax0)
  exact gb2_cComp (gb2_cDni B) (gb2_cNegCongr hi)

/-- The same predicate B controls all three clauses when the output label is absent freely. -/
theorem gb2_cSelectPad (a N B h : Nat) (ha : a < N) (hah : a ≠ h)
    (hp : cPureMem B = true) (hf : cFree a B = false) :
    OldCGB2Proof (cEx a (cSelection a (cPad N B) h B B)) := by
  have hv := gb2_cVacQuant_neg a B hp hf
  have hq := gb2_cComp hv (gb2_cRM a _ _ (gb2_cK (cI B cF) (cQ N 0)))
  exact gb2_cSelection a _ h B B (Nat.ne_of_lt (Nat.lt_trans ha (cPad_gt N B))) hah
    (gb2_cPad_neg N B) (gb2_cComp (gb2_cNegCongr hq) (gb2_cDne B))

/-- A refutable source code suffices for an arbitrary column cover. -/
theorem gb2_cCover (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) (hd : OldCGB2Proof (cI d cF)) :
    OldCGB2Proof (cEx a (cQ h (cI (cMt h d) (cMt h a)))) := by
  have hs : OldCGB2Proof (cI (cMt h d) (cAnd (cMt h d) (cI d cF))) :=
    @cGB2ProvL_imp_intro [] _ _ (gb2_cAnd_intro (cGB2ProvL_head _ _) (cGB2ProvL_of_proof hd))
  refine OldCGB2Proof.mp (gb2_cExRM a ?_) (gb2_cSelect a d h had hah)
  exact gb2_cComp (gb2_cAnd_elimL _ _) (gb2_cRM h _ _ (OldCGB2Proof.mp (gb2_cB _ _ _) hs))

/-! ## Copy a column between arbitrary labels, including a different probe -/

def cColIncl (i x y : Nat) := cQ i (cI (cMt i x) (cMt i y))
def cColEq (i x y : Nat) := cQ i (cIff (cMt i x) (cMt i y))

theorem cPureMem_cColIncl (i x y : Nat) : cPureMem (cColIncl i x y) = true := by
  rw [cColIncl, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cMt]; rfl

theorem cPureMem_cColEq (i x y : Nat) : cPureMem (cColEq i x y) = true := by
  simp only [cColEq, cIff, cAnd, cPureMem_cQ, cPureMem_cI, cPureMem_cMt, cPureMem_cF,
    Bool.and_self]

theorem cFree_cColIncl {v i x y : Nat} (hvx : v ≠ x) (hvy : v ≠ y) :
    cFree v (cColIncl i x y) = false := by
  by_cases h : v = i
  · rw [cColIncl, cFree_cQ, ite_eq_left h]
  simp only [cColIncl, cFree_cQ, ite_eq_right h, cFree_cI, cFree_cMt,
    natEq_false_of_ne hvx, natEq_false_of_ne hvy, natEq_false_of_ne h, Bool.or_self]

theorem cFree_cColEq {v i x y : Nat} (hvx : v ≠ x) (hvy : v ≠ y) :
    cFree v (cColEq i x y) = false := by
  by_cases h : v = i
  · rw [cColEq, cFree_cQ, ite_eq_left h]
  simp only [cColEq, cIff, cAnd, cFree_cQ, ite_eq_right h, cFree_cI, cFree_cMt,
    cFree_cF, natEq_false_of_ne hvx, natEq_false_of_ne hvy, natEq_false_of_ne h, Bool.or_self]

theorem gb2_cColRefl (i x : Nat) : OldCGB2Proof (cColEq i x x) :=
  OldCGB2Proof.gen i (@gb2_cAnd_intro [] _ _ (gb2_cId _) (gb2_cId _))

theorem cPureMem_cAnd (a b : Nat) : cPureMem (cAnd a b) = (cPureMem a && cPureMem b) := by
  simp only [cAnd, cPureMem_cI, cPureMem_cF, Bool.and_true]

theorem cFree_cAnd (v a b : Nat) : cFree v (cAnd a b) = (cFree v a || cFree v b) := by
  simp only [cAnd, cFree_cI, cFree_cF, Bool.or_false]

theorem cPureMem_cSelection {a d h B : Nat} (hp : cPureMem B = true) :
    cPureMem (cSelection a d h B B) = true := by
  simp only [cSelection, cPureMem_cAnd, cPureMem_cI, cPureMem_cQ, cPureMem_cMt, hp,
    Bool.and_self]

private theorem gb2_cPullCover (X D B Y : Nat) :
    OldCGB2Proof (cI (cI X D) (cI (cI (cAnd D B) Y) (cI (cAnd X B) Y))) := by
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
  have h := cGB2ProvL_head (cAnd X B) [cI (cAnd D B) Y,cI X D]
  have hxd : cGB2ProvL [cAnd X B,cI (cAnd D B) Y,cI X D] (cI X D) :=
    cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
    (gb2_cAnd_intro (cGB2ProvL_mp hxd (gb2_cAnd_left h)) (gb2_cAnd_right h))

/-- Pointed selection for any refutable source x, with any pure predicate B omitting y freely.
    The row i may be free in B. The intermediate padding label exceeds the entire conclusion. -/
theorem gb2_cRawPS (i x y B : Nat) (hyx : y ≠ x) (hyi : y ≠ i)
    (hx : OldCGB2Proof (cI x cF)) (hpB : cPureMem B = true) (hfB : cFree y B = false) :
    OldCGB2Proof (cEx y (cSelection y x i B B)) := by
  let E := cEx y (cSelection y x i B B)
  let N := E + i + x + y + 1
  let d := cPad N B
  have hd : N < d := cPad_gt _ _
  have hdy : d ≠ y := by unfold N at hd; omega
  have hdx : d ≠ x := by unfold N at hd; omega
  have hdi : d ≠ i := by unfold N at hd; omega
  let V := cColIncl i x d
  let S := cSelection y d i B B
  have hp : cPureMem E = true := (cPureMem_cEx _ _).trans (cPureMem_cSelection hpB)
  have hvd : cFree d E = false := cFree_of_le (by unfold N at hd; omega)
  have hvy : cFree y E = false := by unfold E; rw [cFree_cEx, ite_eq_left rfl]
  have hcov : OldCGB2Proof (cEx d V) := gb2_cCover d x i hdx hdi hx
  have hs : OldCGB2Proof (cEx y S) := gb2_cSelectPad y N B i (by unfold N; omega) hyi hpB hfB
  have hV : OldCGB2Proof (cI V (cQ y V)) :=
    gb2_cVacQuant y V (cPureMem_cColIncl _ _ _) (cFree_cColIncl hyx hdy.symm)
  refine @cGB2ProvL_exE [] d V E (by simp) (gb2_cVacQuant_neg d E hp hvd) hcov ?_
  refine @cGB2ProvL_exE [V] y S E ?_ (gb2_cVacQuant_neg y E hp hvy) (cGB2ProvL_of_proof hs) ?_
  · intro c hc; rw [List.mem_singleton] at hc; subst c; exact hV
  have hL := cGB2ProvL_head S [V]
  have hR := cGB2ProvL_tail (a := S) (cGB2ProvL_head V [])
  have hlogic := OldCGB2Proof.gen i (gb2_cPullCover (cMt i x) (cMt i d) B (cMt i y))
  have he : cGB2ProvL [S,V] (cSelection y x i B B) :=
    gb2_cAnd_intro
      (cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof hlogic) hR) (gb2_cAnd_left hL))
      (gb2_cAnd_right hL)
  exact cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cExI y _ (cPureMem_cSelection hpB))) he

/-- x is an ordinary object code. y can equal x and can also denote a second probe. -/
theorem gb2_cCopy (i x y : Nat) (hiy : i ≠ y) (hx : OldCGB2Proof (cI x cF)) :
    OldCGB2Proof (cEx y (cColEq i x y)) := by
  by_cases hyx : y = x
  · subst y; exact OldCGB2Proof.mp (gb2_cExI x _ (cPureMem_cColEq i x x)) (gb2_cColRefl i x)
  let X := cMt i x
  let Y := cMt i y
  let S := cSelection y x i X X
  have hs : OldCGB2Proof (cEx y S) :=
    gb2_cRawPS i x y X hyx hiy.symm hx (cPureMem_cMt _ _) (by
      unfold X; rw [cFree_cMt, natEq_false_of_ne hyx, natEq_false_of_ne hiy.symm]; rfl)
  have hi : OldCGB2Proof (cI X (cAnd X X)) :=
    @cGB2ProvL_imp_intro [] _ _ (gb2_cAnd_intro (cGB2ProvL_head _ _) (cGB2ProvL_head _ _))
  have hxy := gb2_cRM i _ _ (OldCGB2Proof.mp (gb2_cB _ _ Y) hi)
  have hS := cGB2ProvL_head S []
  refine OldCGB2Proof.mp (gb2_cExRM y (@cGB2ProvL_imp_intro [] _ _ ?_)) hs
  exact cGB2ProvL_qmp (cGB2ProvL_qmp (cGB2ProvL_of_proof
    (OldCGB2Proof.gen i (gb2_cAnd_intro2 (cI X Y) (cI Y X))))
    (cGB2ProvL_mp (cGB2ProvL_of_proof hxy) (gb2_cAnd_left hS)))
    (gb2_cAnd_left (gb2_cAnd_right hS))

#print axioms gb2_cT
#print axioms gb2_cFour
#print axioms gb2_cAxA1
#print axioms gb2_cVacQuant
#print axioms gb2_cVM
#print axioms gb2_cSelect
#print axioms gb2_cSelectPad
#print axioms gb2_cCover
#print axioms gb2_cRawPS
#print axioms gb2_cCopy
end ConjectureMachines.Zf173.Logic

#print axioms ConjectureMachines.Zf173.Logic.gb2_cT
#print axioms ConjectureMachines.Zf173.Logic.gb2_cFour
