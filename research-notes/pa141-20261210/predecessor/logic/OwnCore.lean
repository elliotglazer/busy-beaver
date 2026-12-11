/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Modified for the point rule of absence150 (including the numerical coding and restricted axioms), 5 December 2026.
module
public import FOLCore
@[expose] public section
namespace Own
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  simp only [tri]; omega

theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [tri_succ]; omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    if hab : a ≤ b then
      have := ih hab; rw [tri_succ]; omega
    else
      have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Cantor pairing `tri (x + y) + y`. -/
def pOld (x y : Nat) : Nat := tri (x + y) + y

def uOldAux (k s : Nat) : Nat × Nat :=
  if h : k ≤ s then (s - k, k)
  else uOldAux (k - (s + 1)) (s + 1)
termination_by k
decreasing_by omega

def uOld (n : Nat) : Nat × Nat := uOldAux n 0

private theorem uOldAux_step (k s : Nat) :
    uOldAux (k + (s + 1)) s = uOldAux k (s + 1) := by
  rw [uOldAux, dite_eq_right (by omega)]
  have hsub : k + (s + 1) - (s + 1) = k := by omega
  rw [hsub]

private theorem uOldAux_tri_add (d s y : Nat) (hy : y ≤ s + d) :
    uOldAux (tri (s + d) - tri s + y) s = (s + d - y, y) := by
  induction d generalizing s with
  | zero =>
    have h0 : tri (s + 0) - tri s + y = y := by simp
    rw [h0, uOldAux, dite_eq_left (by omega)]
    simp
  | succ d ih =>
    have h1 : s + (d + 1) = (s + 1) + d := by omega
    have h2 : tri (s + 1) = tri s + s + 1 := tri_succ s
    have h3 : tri (s + 1) ≤ tri ((s + 1) + d) := tri_mono (by omega)
    have htri : tri (s + (d + 1)) - tri s + y =
        (tri ((s + 1) + d) - tri (s + 1) + y) + (s + 1) := by
      rw [h1]; omega
    rw [htri, uOldAux_step, ih (s + 1) (by omega), h1]

@[simp]
theorem uOld_pOld (x y : Nat) : uOld (pOld x y) = (x, y) := by
  unfold uOld pOld
  have h := uOldAux_tri_add (x + y) 0 y (by omega)
  simpa [tri_zero] using h

private theorem pOld_uOldAux (k s : Nat) :
    pOld (uOldAux k s).1 (uOldAux k s).2 = tri s + k := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [uOldAux]
    if hk : k ≤ s then
      rw [dite_eq_left hk]
      simp only [pOld]
      have hsum : s - k + k = s := by omega
      rw [hsum]
    else
      rw [dite_eq_right hk]
      have hlt : k - (s + 1) < k := by omega
      rw [ih (k - (s + 1)) hlt (s + 1), tri_succ]
      omega

@[simp]
theorem pOld_uOld (n : Nat) : pOld (uOld n).1 (uOld n).2 = n := by
  have h := pOld_uOldAux n 0
  simpa [uOld, tri_zero] using h

theorem left_le_pOld (x y : Nat) : x ≤ pOld x y := by
  unfold pOld; have := le_tri (x + y); omega

theorem right_le_pOld (x y : Nat) : y ≤ pOld x y := by
  unfold pOld; omega


def cPair (x y : Nat) := pOld y x
def cUnpair (n : Nat) := (uOld n).swap
@[simp] theorem cUnpair_cPair (x y : Nat) : cUnpair (cPair x y) = (x,y) := by
  simp [cUnpair, cPair]
@[simp] theorem cPair_cUnpair (n : Nat) : cPair (cUnpair n).1 (cUnpair n).2 = n :=
  pOld_uOld n
theorem left_le_cPair (x y : Nat) : x ≤ cPair x y := right_le_pOld y x
theorem right_le_cPair (x y : Nat) : y ≤ cPair x y := left_le_pOld y x
theorem cUnpair_fst_le (n : Nat) : (cUnpair n).1 ≤ n := by
  have h := left_le_cPair (cUnpair n).1 (cUnpair n).2
  rwa [cPair_cUnpair] at h

theorem cUnpair_snd_le (n : Nat) : (cUnpair n).2 ≤ n := by
  have h := right_le_cPair (cUnpair n).1 (cUnpair n).2
  rwa [cPair_cUnpair] at h

theorem cUnpair_dec_fst_lt {c : Nat} (hc : ¬ c < 4) : (cUnpair ((c - 4) / 4)).1 < c := by
  have := cUnpair_fst_le ((c - 4) / 4); omega

theorem cUnpair_dec_snd_lt {c : Nat} (hc : ¬ c < 4) : (cUnpair ((c - 4) / 4)).2 < c := by
  have := cUnpair_snd_le ((c - 4) / 4); omega

def cI (a b : Nat) : Nat := 4 * cPair a b + 4
def cQ (x a : Nat) : Nat := 4 * cPair a x + 5
def cM (a b : Nat) : Nat := 4 * cPair a b + 6
def cE (a b : Nat) : Nat := 4 * cPair a b + 7
abbrev cF : Nat := 1

theorem left_le_cI (a b : Nat) : a ≤ cI a b := by
  unfold cI; have := left_le_cPair a b; omega

theorem right_le_cI (a b : Nat) : b ≤ cI a b := by
  unfold cI; have := right_le_cPair a b; omega

theorem left_lt_cI (a b : Nat) : a < cI a b := by
  unfold cI; have := left_le_cPair a b; omega

theorem right_lt_cI (a b : Nat) : b < cI a b := by
  unfold cI; have := right_le_cPair a b; omega

theorem left_lt_cM (a b : Nat) : a < cM a b := by
  unfold cM; have := left_le_cPair a b; omega

theorem right_lt_cM (a b : Nat) : b < cM a b := by
  unfold cM; have := right_le_cPair a b; omega

theorem left_lt_cE (a b : Nat) : a < cE a b := by
  unfold cE; have := left_le_cPair a b; omega

theorem right_lt_cE (a b : Nat) : b < cE a b := by
  unfold cE; have := right_le_cPair a b; omega

theorem right_lt_cQ (x a : Nat) : x < cQ x a := by
  unfold cQ; have := right_le_cPair a x; omega

theorem body_lt_cQ (x a : Nat) : a < cQ x a := by
  unfold cQ; have := left_le_cPair a x; omega
def cImpList : List Nat → Nat → Nat
  | [], φ => φ
  | a :: L, φ => cI a (cImpList L φ)

/-- `A16(a, d, h) := ∀h.(¬∀h.a → d) → (¬∀h.d → a)`. -/
def cAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cI (cI (cQ h a) cF) d)) (cI (cI (cQ h d) cF) a)
/-- `A7(a, d, h, u) := ((a → u) → d) → ((d → a) → (h → a))` (Łukasiewicz). -/
def cAxA7 (a d h u : Nat) : Nat := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

/-- `VM(a, d, h) := M'(d, h) → ∀a. M'(d, h)`. -/
def cVMQ (a d h : Nat) : Nat := cI (cM d h) (cQ a (cM d h))

def mat (x y b a : Nat) :=
  cI (cI (cI y x) b) (cI (cI y (cI a cF)) cF)
def bad (d a h : Nat) :=
  cI (cI (cM d h) (cQ d a)) (cI (cQ h (mat (cM a h) (cM d h) (cQ d a) a)) cF)
def gate (d a h : Nat) := cI (cI (cVMQ d a h) (cQ d (bad d a h))) cF
def Zf (a p q : Nat) := cI (cI (cQ a p) cF) q
def fused (a p q : Nat) :=
  cI (cQ a (cQ p (Zf a p q)))
    (cI (cI (cQ a (cQ p (cQ a q))) (cI q cF)) p)
inductive CGB2Proof : Nat → Prop
  | ax0 : CGB2Proof 0
  | fuse (a p q : Nat) : CGB2Proof (fused a p q)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (d a h : Nat) (hd : d ≠ a) (he : d ≠ h) : CGB2Proof (gate d a h)
  | mp {a b : Nat} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : Nat) {a : Nat} : CGB2Proof a → CGB2Proof (cQ d a)

def CGB2Inconsistent := CGB2Proof 1
-- The 35-step condensed detachment derivation (`gb2_luk1..32` below) encodes
-- Jan Łukasiewicz's (1948) single-axiom propositional proof following
-- Christoph Wernhard & Wolfgang Bibel (2023, *Investigations into Proof Structures*,
-- `arXiv:2304.12827`, `img4/gen_proptable_luk_02.tex`).
private theorem gb2_luk1 (v0 v1 v2 v3 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) (cI v3 v0))) :=
  CGB2Proof.axA7 v0 v2 v3 v1 h0

private theorem gb2_luk2 (v0 v1 v2 v3 v4 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI v1 v3)) (cI v4 (cI v1 v3))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v3) v0 (cI (cI v0 v1) (cI v2 v1)) v4
    (Nat.le_trans (left_le_cI v0 v1) (left_le_cI _ _))) (gb2_luk1 v1 v3 v0 v2 h0)

private theorem gb2_luk3 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI (cI v3 v1) (cI v4 v1)))
      (cI v5 (cI (cI v3 v1) (cI v4 v1)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI v3 v1) (cI v4 v1)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk2 v3 v1 v4 v2 v0 h0)

private theorem gb2_luk4 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v1) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk3 (cI v1 0) v1 v2 (cI v1 v2) v3 v0 (right_le_cI v1 v2))
    (gb2_luk1 v1 0 (cI v1 v2) v3 (Nat.zero_le _))

private theorem gb2_luk5 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v0) (cI v2 v0)) :=
  CGB2Proof.mp (gb2_luk4 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk6 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v1 v2)) (cI v3 (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk1 (cI v1 v2) v1 (cI v0 v1) v3 (right_le_cI v0 v1)) (gb2_luk5 v1 v2 v0)

private theorem gb2_luk7 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 v1)) (cI v4 (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 v1) (cI v1 v2) (cI v0 (cI v1 v2)) v4
    (right_le_cI v0 (cI v1 v2))) (gb2_luk6 v3 v1 v2 v0)

private theorem gb2_luk8 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI v2 v4))) (cI v5 (cI v3 (cI v2 v4)))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI v2 v4)) (cI v1 v2) (cI v0 (cI v1 v2)) v5
    (right_le_cI v0 (cI v1 v2))) (gb2_luk7 v3 v2 v4 v1 v0)

private theorem gb2_luk9 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk8 (cI v3 0) v1 v2 (cI (cI v1 v2) v3) v3 v0)
    (gb2_luk1 v3 0 (cI v1 v2) v2 (Nat.zero_le _))

private theorem gb2_luk10 (v0 v1 v2 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI v1 v2)) :=
  CGB2Proof.mp (gb2_luk9 0 v0 v1 v2) CGB2Proof.ax0

private theorem gb2_luk11 (v0 v1 v2 : Nat) :
    CGB2Proof (cI v0 (cI (cI v0 v1) (cI v2 v1))) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) (cI v2 v1)))
    (gb2_luk1 v1 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk12 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) (cI v3 v2)) v0) (cI v4 v0)) :=
  CGB2Proof.mp (gb2_luk1 v0 v1 (cI (cI (cI v0 v1) v2) (cI v3 v2)) v4
    (Nat.le_trans (Nat.le_trans (right_le_cI v0 v1) (left_le_cI _ _)) (left_le_cI _ _)))
    (gb2_luk11 (cI v0 v1) v2 v3)

private theorem gb2_luk13 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 (cI (cI (cI v1 v2) v3)
      (cI v4 v3)))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v2) v3) (cI v4 v3)) v1 (cI v0 v1) v5
    (right_le_cI v0 v1)) (gb2_luk12 v1 v2 v3 v4 v0)

private theorem gb2_luk14 (v0 v1 v2 v3 v4 v5 v6 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) (cI v5 v1)) (cI v6 (cI v5 v1))) :=
  CGB2Proof.mp (gb2_luk1 (cI v5 v1) (cI (cI (cI v1 v2) v3) (cI v4 v3))
    (cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3))) v6
    (right_le_cI v0 (cI (cI (cI v1 v2) v3) (cI v4 v3)))) (gb2_luk13 v5 v1 v2 v3 v4 v0)

private theorem gb2_luk15 (v0 v1 v2 v3 v4 v5 v6 v7 : Nat) :
    CGB2Proof (cI (cI (cI v0 (cI v1 v2)) (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))
      (cI v7 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))))) :=
  CGB2Proof.mp (gb2_luk1 (cI v3 (cI (cI (cI v2 v4) v5) (cI v6 v5))) (cI v1 v2) (cI v0 (cI v1 v2)) v7
    (right_le_cI v0 (cI v1 v2))) (gb2_luk14 v3 v2 v4 v5 v6 v1 v0)

private theorem gb2_luk16 (v0 v1 v2 v3 v4 v5 : Nat) :
    CGB2Proof (cI v0 (cI (cI (cI v1 v2) (cI v3 v4)) (cI (cI (cI v2 v5) v4) (cI v3 v4)))) :=
  CGB2Proof.mp (gb2_luk15 (cI (cI v3 v4) 0) v1 v2 (cI (cI v1 v2) (cI v3 v4)) v5 v4 v3 v0)
    (gb2_luk1 (cI v3 v4) 0 (cI v1 v2) (cI (cI v2 v5) v4) (Nat.zero_le _))

private theorem gb2_luk17 (v0 v1 v2 v3 v4 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI (cI v1 v4) v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk16 0 v0 v1 v2 v3 v4) CGB2Proof.ax0

private theorem gb2_luk18 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI v0 v1) (cI v2 v3)) (cI (cI v0 v3) (cI v2 v3))) :=
  CGB2Proof.mp (gb2_luk17 (cI v3 0) v0 (cI v0 v3) (cI v2 v3) v1)
    (gb2_luk1 v3 0 v0 v2 (Nat.zero_le _))

private theorem gb2_luk19 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI v0 (cI v1 v2)) (cI (cI (cI v0 v3) v2) (cI v1 v2))) :=
  CGB2Proof.mp (gb2_luk18 v0 v3 (cI (cI v0 v3) v2) (cI v1 v2)) (gb2_luk11 (cI v0 v3) v2 v1)

private theorem gb2_luk20 (v0 v1 v2 v3 v4 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v3) (cI v4 v0)) (cI (cI v2 v0) (cI v4 v0))) :=
  CGB2Proof.mp (gb2_luk19 (cI (cI v0 v1) v2) (cI v2 v0) (cI v4 v0) v3) (gb2_luk1 v0 v1 v2 v4 h0)

private theorem gb2_luk21 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) (cI v2 v1)) (cI (cI (cI v1 v3) v0) v4))
      (cI v5 (cI (cI (cI v1 v3) v0) v4))) :=
  CGB2Proof.mp (gb2_luk1 (cI (cI (cI v1 v3) v0) v4) (cI v2 v1) (cI (cI v0 v1) (cI v2 v1)) v5
    (right_le_cI (cI v0 v1) (cI v2 v1))) (gb2_luk20 v1 v3 v0 v4 v2 h0)

private theorem gb2_luk22 (v0 v1 v2 v3 v4 v5 : Nat) (h0 : v3 ≤ cI v4 v2) (h1 : v5 ≤ v4) :
    CGB2Proof (cI v0 (cI (cI (cI (cI v1 v2) v3) (cI v4 v2)) (cI (cI (cI v2 v5) v4) (cI v1 v2)))) :=
  CGB2Proof.mp (gb2_luk21 (cI v4 v2) (cI v1 v2) (cI (cI v2 v5) v4) v3
    (cI (cI (cI v2 v5) v4) (cI v1 v2)) v0 h0)
    (gb2_luk21 v4 v2 v1 v5 (cI v1 v2) (cI (cI (cI v1 v2) v3) (cI v4 v2)) h1)

private theorem gb2_luk23 (v0 v1 v2 v3 v4 : Nat) (h0 : v2 ≤ cI v3 v1) (h1 : v4 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v3) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk22 0 v0 v1 v2 v3 v4 h0 h1) CGB2Proof.ax0

private theorem gb2_luk24 (v0 v1 v2 v3 v4 : Nat) (h0 : v4 ≤ v0) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI v3 v1)) (cI (cI (cI v1 v4) v0) (cI v3 v1))) :=
  CGB2Proof.mp (gb2_luk17 (cI (cI v3 v1) 0) (cI v0 v1) (cI (cI v1 v4) v0) (cI v3 v1) v2)
    (gb2_luk23 v3 v1 0 v0 v4 (Nat.zero_le _) h0)

private theorem gb2_luk25 (v0 v1 v2 v3 : Nat) (h0 : v2 ≤ v3) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) v3) (cI (cI v3 v1) (cI v0 v1))) :=
  CGB2Proof.mp (gb2_luk24 v3 (cI v0 v1) (cI v0 v1) (cI v3 v1) v2 h0) (gb2_luk18 v3 (cI v0 v1) v0 v1)

private theorem gb2_luk26 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI v1 v1)) :=
  CGB2Proof.mp (gb2_luk6 (cI v1 0) v1 v1 v0) (gb2_luk5 v1 0 v1)

theorem gb2_cId (a : Nat) : CGB2Proof (cI a a) :=
  CGB2Proof.mp (gb2_luk26 0 a) CGB2Proof.ax0

private theorem gb2_luk28 (v0 v1 v2 : Nat) (h0 : v1 ≤ v2) :
    CGB2Proof (cI (cI (cI v0 v1) v2) (cI (cI v2 v0) v0)) :=
  CGB2Proof.mp (gb2_luk24 v2 v0 v0 (cI v2 v0) v1 h0) (gb2_cId (cI (cI v2 v0) v0))

private theorem gb2_luk29 (v0 v1 : Nat) : CGB2Proof (cI v0 (cI (cI v0 v1) v1)) :=
  CGB2Proof.mp (gb2_luk10 (cI v1 0) v0 (cI (cI v0 v1) v1)) (gb2_luk28 v1 0 v0 (Nat.zero_le _))

private theorem gb2_luk30 (v0 v1 v2 : Nat) : CGB2Proof (cI (cI v0 v1) (cI (cI (cI v0 v2) v1) v1)) :=
  CGB2Proof.mp (gb2_luk18 v0 v2 (cI (cI v0 v2) v1) v1) (gb2_luk29 (cI v0 v2) v1)

private theorem gb2_luk31 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI v0 v1) v2) (cI (cI (cI v0 v3) v1) v1)) (cI (cI (cI v0 v3) v1) v1)) :=
  CGB2Proof.mp (gb2_luk30 (cI v0 v1) (cI (cI (cI v0 v3) v1) v1) v2) (gb2_luk30 v0 v1 v3)

private theorem gb2_luk32 (v0 v1 v2 v3 : Nat) :
    CGB2Proof (cI (cI (cI (cI (cI v0 v1) v2) v2) v3) (cI (cI v0 v2) v3)) :=
  CGB2Proof.mp (gb2_luk25 (cI v0 v2) v3 (cI (cI (cI v0 v1) v2) v2)
    (cI (cI (cI v0 v1) v2) v2) (Nat.le_refl _)) (gb2_luk31 v0 v2 v3 v1)

theorem gb2_cB (a b c : Nat) : CGB2Proof (cI (cI a b) (cI (cI b c) (cI a c))) :=
  CGB2Proof.mp (gb2_luk32 a c b (cI (cI b c) (cI a c))) (gb2_luk25 a c b b (Nat.le_refl _))

theorem gb2_cPeirce (a b : Nat) : CGB2Proof (cI (cI (cI a b) a) a) :=
  CGB2Proof.mp (gb2_luk30 a a b) (gb2_cId a)

theorem gb2_cK (a b : Nat) : CGB2Proof (cI a (cI b a)) :=
  CGB2Proof.mp (gb2_luk10 (cI 0 b) a (cI b a)) (gb2_luk10 0 b a)

theorem gb2_cComp {a b c : Nat} (hab : CGB2Proof (cI a b)) (hbc : CGB2Proof (cI b c)) :
    CGB2Proof (cI a c) :=
  CGB2Proof.mp (CGB2Proof.mp (gb2_cB a b c) hab) hbc

theorem gb2_cSwap (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI b (cI a c))) :=
  gb2_cComp (gb2_cB a (cI b c) c) (CGB2Proof.mp (gb2_cB b (cI (cI b c) c) (cI a c)) (gb2_luk29 b c))

theorem gb2_cB' (a b c : Nat) : CGB2Proof (cI (cI b c) (cI (cI a b) (cI a c))) :=
  CGB2Proof.mp (gb2_cSwap (cI a b) (cI b c) (cI a c)) (gb2_cB a b c)

theorem gb2_cContr (a b : Nat) : CGB2Proof (cI (cI a (cI a b)) (cI a b)) :=
  gb2_cComp (CGB2Proof.mp
    (gb2_cB (cI (cI a b) a) a (cI a b)) (gb2_cPeirce a b)) (gb2_cPeirce (cI a b) a)

theorem gb2_cS (a b c : Nat) : CGB2Proof (cI (cI a (cI b c)) (cI (cI a b) (cI a c))) :=
  gb2_cComp
    (CGB2Proof.mp (gb2_cB' a (cI b c) (cI (cI a b) (cI a c))) (gb2_cB' a b c))
    (gb2_cComp (gb2_cSwap a (cI a b) (cI a c))
      (CGB2Proof.mp (gb2_cB' (cI a b) (cI a (cI a c)) (cI a c)) (gb2_cContr a c)))

/-- The bare point target gives T by positive reasoning alone. -/
theorem ownPointT (a p : Nat) : CGB2Proof (cI (cQ a p) p) := by
  let q := cI (cQ a p) cF
  have w := CGB2Proof.mp (.fuse a p q) (.gen a (.gen p (gb2_cId q)))
  exact gb2_cComp (gb2_luk29 _ _) (gb2_cComp (gb2_cK _ _) w)

theorem transposed (a p q : Nat) (z : CGB2Proof (Zf a p q)) :
    CGB2Proof (cI (cI (cQ a q) cF) p) := by
  have w := CGB2Proof.mp (.fuse a p q) (.gen a (.gen p z))
  let t := cQ a (cQ p (cQ a q))
  have strip : CGB2Proof (cI t (cQ a q)) :=
    gb2_cComp (ownPointT a _) (ownPointT p _)
  have h := CGB2Proof.mp (gb2_cB t (cQ a q) cF) strip
  have v := CGB2Proof.mp (gb2_cB' t cF (cI q cF)) (gb2_cK cF q)
  exact gb2_cComp h (gb2_cComp v w)

/-- Ex falso `cF → x` from `A16` (instantiated at the theorem `T := cF → cF`). -/
theorem gb2_cExFalso (x : Nat) : CGB2Proof (cI cF x) := by
  let T := cI cF cF
  have h1 : CGB2Proof (cI (cI (cQ 0 x) cF) T) := CGB2Proof.mp (gb2_cK T _) (gb2_cId cF)
  have h2 : CGB2Proof (cI (cI (cQ 0 T) cF) x) :=
    transposed 0 x T h1
  exact gb2_cComp (gb2_cK cF (cQ 0 T)) h2

/-- `cF = 1` refutes to the machine's halting atom `1` (`EFQ(1)`). -/
theorem cgb2Inconsistent_of_cF (h : CGB2Proof cF) : CGB2Inconsistent :=
  CGB2Proof.mp (gb2_cExFalso 1) h

theorem gb2_cDne (x : Nat) : CGB2Proof (cI (cI (cI x cF) cF) x) :=
  gb2_cComp (CGB2Proof.mp (gb2_cB' (cI x cF) cF x) (gb2_cExFalso x)) (gb2_cPeirce x cF)

abbrev cGB2ProvL (L : List Nat) (φ : Nat) : Prop := CGB2Proof (cImpList L φ)

theorem cGB2ProvL_of_proof {L : List Nat} {φ : Nat} (h : CGB2Proof φ) : cGB2ProvL L φ := by
  induction L with
  | nil => exact h
  | cons a _ ih => exact CGB2Proof.mp (gb2_cK _ a) ih

theorem cGB2ProvL_head (a : Nat) (L : List Nat) : cGB2ProvL (a :: L) a := by
  induction L with
  | nil => exact gb2_cId a
  | cons b L ih => exact CGB2Proof.mp (gb2_cSwap b a (cImpList L a)) (CGB2Proof.mp (gb2_cK _ b) ih)

theorem cGB2ProvL_tail {a : Nat} {L : List Nat} {φ : Nat} (h : cGB2ProvL L φ) :
    cGB2ProvL (a :: L) φ :=
  CGB2Proof.mp (gb2_cK _ a) h

theorem cGB2ProvL_mem {L : List Nat} {φ : Nat} (h : φ ∈ L) : cGB2ProvL L φ := by
  induction L with
  | nil => cases h
  | cons a L ih =>
    cases h with
    | head => exact cGB2ProvL_head φ L
    | tail _ hmem => exact cGB2ProvL_tail (ih hmem)

private theorem cGB2ImpList_mp (L : List Nat) (a b : Nat) :
    CGB2Proof (cI (cImpList L (cI a b)) (cI (cImpList L a) (cImpList L b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons y L ih =>
    exact gb2_cComp (CGB2Proof.mp (gb2_cB' y _ _) ih) (gb2_cS y (cImpList L a) (cImpList L b))

theorem cGB2ProvL_mp {L : List Nat} {a b : Nat} (h1 : cGB2ProvL L (cI a b)) (h2 : cGB2ProvL L a) :
    cGB2ProvL L b :=
  CGB2Proof.mp (CGB2Proof.mp (cGB2ImpList_mp L a b) h1) h2

private theorem cGB2ImpList_push_in (a : Nat) (L : List Nat) (b : Nat) :
    CGB2Proof (cI (cI a (cImpList L b)) (cImpList L (cI a b))) := by
  induction L with
  | nil => exact gb2_cId (cI a b)
  | cons x L ih => exact gb2_cComp (gb2_cSwap a x (cImpList L b)) (CGB2Proof.mp (gb2_cB' x _ _) ih)

theorem cGB2ProvL_imp_intro {L : List Nat} {a b : Nat} (h : cGB2ProvL (a :: L) b) :
    cGB2ProvL L (cI a b) :=
  CGB2Proof.mp (cGB2ImpList_push_in a L b) h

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
theorem gb2_cDni (x : Nat) : CGB2Proof (cI x (cI (cI x cF) cF)) := gb2_luk29 x cF

/-! ## 4. Quantifier, Equality, and `G` Hilbert Completeness -/

/-! ### 4.1 Quantifier basics from `A16`, `A5'`, `A2` -/

theorem gb2_cAxA6 (d h : Nat) : CGB2Proof (cI (cI (cQ d (cI (cQ d h) cF)) cF) h) :=
  transposed d h _ (gb2_cId (cI (cQ d h) cF))

theorem gb2_cRM (d X Y : Nat) (hXY : CGB2Proof (cI X Y)) : CGB2Proof (cI (cQ d X) (cQ d Y)) := by
  let arg := cI (cQ d X) cF
  have hst1 : CGB2Proof (cI (cI (cQ d arg) cF) Y) := gb2_cComp (gb2_cAxA6 d X) hXY
  have hcontra : CGB2Proof (cI (cI (cQ d Y) cF) arg) :=
    transposed d arg Y hst1
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne (cQ d Y)))
    (cGB2ProvL_imp_intro ?_))
  exact cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hcontra) (cGB2ProvL_head _ _))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))

theorem gb2_cAxA1 (a d h : Nat) : CGB2Proof (cI (cQ d a) (cI (cQ d (cI a h)) (cQ d h))) := by
  let arg := cI (cQ d a) (cI (cQ d (cI a h)) cF)
  have ht1 : CGB2Proof (cI (cI a cF) (cQ d (cI (cQ d a) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d a)) (cGB2ProvL_head _ _))
  have hrm1 : CGB2Proof (cI (cQ d (cI (cQ d a) cF)) (cQ d arg)) := by
    refine gb2_cRM d (cI (cQ d a) cF) arg ?_
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (a := cQ d a) (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.head _))))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
  have hbr1 : CGB2Proof (cI (cI a cF) (cQ d arg)) := gb2_cComp ht1 hrm1
  have ht3 : CGB2Proof (cI (cI (cI a h) cF) (cQ d (cI (cQ d (cI a h)) cF))) := by
    refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cDne _))
      (cGB2ProvL_imp_intro ?_))
    exact cGB2ProvL_mp (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))
      (cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cAxA6 d (cI a h))) (cGB2ProvL_head _ _))
  have hrm2 : CGB2Proof (cI (cQ d (cI (cQ d (cI a h)) cF)) (cQ d arg)) :=
    gb2_cRM d (cI (cQ d (cI a h)) cF) arg (gb2_cK (cI (cQ d (cI a h)) cF) (cQ d a))
  have hbr2 : CGB2Proof (cI (cI (cI a h) cF) (cQ d arg)) := gb2_cComp ht3 hrm2
  have hant : CGB2Proof (cI (cI (cQ d arg) cF) h) := by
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
  have hr0 : CGB2Proof (cI (cI (cQ d h) cF) arg) :=
    transposed d arg h hant
  refine @cGB2ProvL_imp_intro [] _ _ (cGB2ProvL_imp_intro (cGB2ProvL_mp (cGB2ProvL_of_proof
    (gb2_cDne (cQ d h)))
    (cGB2ProvL_imp_intro ?_)))
  exact cGB2ProvL_mp
    (cGB2ProvL_mp (cGB2ProvL_mp (cGB2ProvL_of_proof hr0) (cGB2ProvL_head _ _))
      (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    (cGB2ProvL_mem (List.Mem.tail _ (List.Mem.head _)))


#print axioms gb2_cAxA1
end Own
