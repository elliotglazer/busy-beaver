-- Adapted for the joint 147-state calculus, December 2026.
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FOLCore

/-!
# Alternating columns for the PA project
Adapted from CGB2Core at ab67d842db2f8a93efec9419fcdcb9ed19f495df.
The fourth tag is unused. All labels and all formula codes are natural numbers.
-/

@[expose] public section

namespace ConjectureMachines.Zf173.Logic

/-! ## 1. Pure Computable Cantor Pairing (`tri (x + y) + y`) & `MUL4P4` 4-Tag Coding -/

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
def pRaw (x y : Nat) : Nat := tri (x + y) + y

def unpairRawAux (k s : Nat) : Nat × Nat :=
  if h : k ≤ s then (s - k, k)
  else unpairRawAux (k - (s + 1)) (s + 1)
termination_by k
decreasing_by omega

def unpairRaw (n : Nat) : Nat × Nat := unpairRawAux n 0

private theorem unpairRawAux_step (k s : Nat) :
    unpairRawAux (k + (s + 1)) s = unpairRawAux k (s + 1) := by
  rw [unpairRawAux, dite_eq_right (by omega)]
  have hsub : k + (s + 1) - (s + 1) = k := by omega
  rw [hsub]

private theorem unpairRawAux_tri_add (d s y : Nat) (hy : y ≤ s + d) :
    unpairRawAux (tri (s + d) - tri s + y) s = (s + d - y, y) := by
  induction d generalizing s with
  | zero =>
    have h0 : tri (s + 0) - tri s + y = y := by simp
    rw [h0, unpairRawAux, dite_eq_left (by omega)]
    simp
  | succ d ih =>
    have h1 : s + (d + 1) = (s + 1) + d := by omega
    have h2 : tri (s + 1) = tri s + s + 1 := tri_succ s
    have h3 : tri (s + 1) ≤ tri ((s + 1) + d) := tri_mono (by omega)
    have htri : tri (s + (d + 1)) - tri s + y =
        (tri ((s + 1) + d) - tri (s + 1) + y) + (s + 1) := by
      rw [h1]; omega
    rw [htri, unpairRawAux_step, ih (s + 1) (by omega), h1]

@[simp]
theorem unpairRaw_pRaw (x y : Nat) : unpairRaw (pRaw x y) = (x, y) := by
  unfold unpairRaw pRaw
  have h := unpairRawAux_tri_add (x + y) 0 y (by omega)
  simpa [tri_zero] using h

private theorem pRaw_unpairRawAux (k s : Nat) :
    pRaw (unpairRawAux k s).1 (unpairRawAux k s).2 = tri s + k := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [unpairRawAux]
    if hk : k ≤ s then
      rw [dite_eq_left hk]
      simp only [pRaw]
      have hsum : s - k + k = s := by omega
      rw [hsum]
    else
      rw [dite_eq_right hk]
      have hlt : k - (s + 1) < k := by omega
      rw [ih (k - (s + 1)) hlt (s + 1), tri_succ]
      omega

@[simp]
theorem pRaw_unpairRaw (n : Nat) : pRaw (unpairRaw n).1 (unpairRaw n).2 = n := by
  have h := pRaw_unpairRawAux n 0
  simpa [unpairRaw, tri_zero] using h

theorem left_le_pRaw (x y : Nat) : x ≤ pRaw x y := by
  unfold pRaw; have := le_tri (x + y); omega

theorem right_le_pRaw (x y : Nat) : y ≤ pRaw x y := by
  unfold pRaw; omega


def cPair (x y : Nat) : Nat := pRaw y x
def cUnpair (z : Nat) : Nat × Nat := (unpairRaw z).swap

@[simp] theorem cUnpair_cPair (x y : Nat) : cUnpair (cPair x y) = (x,y) := by
  unfold cPair cUnpair
  rw [unpairRaw_pRaw]
  rfl

@[simp] theorem cPair_cUnpair (z : Nat) : cPair (cUnpair z).1 (cUnpair z).2 = z :=
  pRaw_unpairRaw z

theorem left_le_cPair (x y : Nat) : x ≤ cPair x y := right_le_pRaw y x
theorem right_le_cPair (x y : Nat) : y ≤ cPair x y := left_le_pRaw y x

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

theorem four_le_cI (a b : Nat) : 4 ≤ cI a b := by unfold cI; omega
theorem four_le_cQ (x a : Nat) : 4 ≤ cQ x a := by unfold cQ; omega
theorem four_le_cM (a b : Nat) : 4 ≤ cM a b := by unfold cM; omega
theorem four_le_cE (a b : Nat) : 4 ≤ cE a b := by unfold cE; omega

theorem cI_ne_cF (a b : Nat) : cI a b ≠ cF := by unfold cI; show _ ≠ 1; omega
theorem cQ_ne_cF (x a : Nat) : cQ x a ≠ cF := by unfold cQ; show _ ≠ 1; omega
theorem cM_ne_cF (a b : Nat) : cM a b ≠ cF := by unfold cM; show _ ≠ 1; omega
theorem cE_ne_cF (a b : Nat) : cE a b ≠ cF := by unfold cE; show _ ≠ 1; omega

/-- Every code `≥ 4` is exactly one of `cI`, `cQ`, `cM`, `cE` applied to its unpaired components. -/
theorem code_cases {c : Nat} (hc : ¬ c < 4) :
    ((c - 4) % 4 = 0 ∧ c = cI (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 1 ∧ c = cQ (cUnpair ((c - 4) / 4)).2 (cUnpair ((c - 4) / 4)).1) ∨
    ((c - 4) % 4 = 2 ∧ c = cM (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) ∨
    ((c - 4) % 4 = 3 ∧ c = cE (cUnpair ((c - 4) / 4)).1 (cUnpair ((c - 4) / 4)).2) := by
  have hre := cPair_cUnpair ((c - 4) / 4)
  have hdm := Nat.div_add_mod (c - 4) 4
  have hlt : (c - 4) % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold cI cQ cM cE
  match h : (c - 4) % 4, hlt with
  | 0, _ => exact Or.inl ⟨rfl, by omega⟩
  | 1, _ => exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  | 2, _ => exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  | 3, _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
  | n + 4, hn => exact absurd hn (by omega)

/-- Structural induction principle over codes (atoms `< 4` and the four tags). -/
theorem code_rec {P : Nat → Prop} (hatom : ∀ c, c < 4 → P c)
    (hI : ∀ a b, P a → P b → P (cI a b)) (hQ : ∀ x a, P a → P (cQ x a))
    (hM : ∀ a b, P (cM a b)) (hE : ∀ a b, P (cE a b)) : ∀ c, P c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    if hc : c < 4 then exact hatom c hc
    else
      have h1 := cUnpair_dec_fst_lt hc
      have h2 := cUnpair_dec_snd_lt hc
      rcases code_cases hc with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
      · rw [he]; exact hI _ _ (ih _ h1) (ih _ h2)
      · rw [he]; exact hQ _ _ (ih _ h1)
      · rw [he]; exact hM _ _
      · rw [he]; exact hE _ _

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

def cImpList : List Nat → Nat → Nat
  | [], φ => φ
  | a :: L, φ => cI a (cImpList L φ)

/-- Pure `natEq`-based variable occurrence predicate on raw codes (zero `Classical.choice`). -/
def cUsesVar (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cUsesVar v (cUnpair ((c - 4) / 4)).1 || cUsesVar v (cUnpair ((c - 4) / 4)).2
    | 1 => natEq v (cUnpair ((c - 4) / 4)).2 || cUsesVar v (cUnpair ((c - 4) / 4)).1
    | _ => natEq v (cUnpair ((c - 4) / 4)).1 || natEq v (cUnpair ((c - 4) / 4)).2
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

def cBoundIn (v : Nat) (c : Nat) : Bool :=
  if _hc : c < 4 then false
  else
    match (c - 4) % 4 with
    | 0 => cBoundIn v (cUnpair ((c - 4) / 4)).1 || cBoundIn v (cUnpair ((c - 4) / 4)).2
    | 1 => natEq v (cUnpair ((c - 4) / 4)).2 || cBoundIn v (cUnpair ((c - 4) / 4)).1
    | _ => false
termination_by c
decreasing_by
  all_goals
    first
    | exact cUnpair_dec_fst_lt (by assumption)
    | exact cUnpair_dec_snd_lt (by assumption)

def cAxA16 (a d h : Nat) : Nat :=
  cI (cQ h (cQ d (cI (cI (cQ h d) a) a)))
    (cI (cI (cQ h (cQ d (cQ h a))) (cI a d)) d)
def cN (a h : Nat) : Nat := cM a h

def cAxA5' (a d h : Nat) : Nat := cI (cQ d (cQ a h)) (cQ a (cQ d (cQ a h)))
def cAxA7 (a d h u : Nat) : Nat := cI (cI (cI a u) d) (cI (cI d a) (cI h a))
def cVMQ (a d h : Nat) : Nat := cI (cN d h) (cQ a (cN d h))
def cPoint (a d h : Nat) : Nat := cI (cN a h) d
def cUpper (a d h : Nat) : Nat := cQ h (cI (cQ a d) (cN a h))
def cLower (a d h : Nat) : Nat := cQ h (cI (cI (cPoint a d h) (cQ h a)) (cN d h))
def cMat (a d h : Nat) : Nat :=
  cI (cI (cI (cN a h) (cN d h)) (cQ a d))
    (cI (cI (cN a h) (cI d a)) a)
def cCoreQ (a d h : Nat) : Nat :=
  cQ a (cI (cQ h (cMat a d h)) (cI (cI (cN a h) (cQ a d)) a))
def cAxG (a d h : Nat) : Nat := cI (cI (cVMQ a d h) (cCoreQ a d h)) a

inductive CGB2Proof : Nat → Prop
  | ax0 : CGB2Proof 0
  | axA16 (a d h : Nat) : CGB2Proof (cAxA16 a d h)
  | axA7 (a d h u : Nat) (hu : u ≤ d) : CGB2Proof (cAxA7 a d h u)
  | axG (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) : CGB2Proof (cAxG a d h)
  | mp {a b : Nat} : CGB2Proof (cI a b) → CGB2Proof a → CGB2Proof b
  | gen (d : Nat) {a : Nat} : CGB2Proof a → CGB2Proof (cQ d a)

/-- Refutability (machine halting target): derivability of the atom `1`. -/
def CGB2Inconsistent : Prop := CGB2Proof 1

end ConjectureMachines.Zf173.Logic
