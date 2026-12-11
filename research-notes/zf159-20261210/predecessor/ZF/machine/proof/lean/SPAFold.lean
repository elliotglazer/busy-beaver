/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Arithmetic decoding helpers and trace proof adapt
Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase.
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Cryptids.Semantics.PA.Zf173.CEnumSoundnessBase
import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase

/-! Definable folds on *all* raw formula codes in arbitrary models of PA.
Both children are evaluated with the same parameter, including for nodes
whose particular operation ignores one or both results. -/
noncomputable section
namespace SPA.Fold
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A

private theorem rc_fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

private theorem rc_sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

private theorem rc_paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

private theorem rc_paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

private theorem rc_fstC_pairC (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

private theorem rc_sndC_pairC (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

private theorem rc_code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

private theorem rc_lt4 (n : ℕ) (h : n < 4) : ((n : ℕ) : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

private theorem rc_dec_cI (a b : PAM M) :
    4 ≤ cIA (PAM M) a b ∧ (cIA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cIA (PAM M) a b - 4) % 4 = 0 :=
  rc_code_div_mod (by rw [cIA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 0 (by decide))

private theorem rc_dec_cQ (x a : PAM M) :
    4 ≤ cQA (PAM M) x a ∧ (cQA (PAM M) x a - 4) / 4 = pairC (PAM M) a x ∧
      (cQA (PAM M) x a - 4) % 4 = 1 :=
  rc_code_div_mod (by rw [cQA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 1 (by decide))

private theorem rc_dec_cM (a b : PAM M) :
    4 ≤ cMA (PAM M) a b ∧ (cMA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cMA (PAM M) a b - 4) % 4 = 2 :=
  rc_code_div_mod (by rw [cMA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 2 (by decide))

private theorem rc_dec_cE (a b : PAM M) :
    4 ≤ cEA (PAM M) a b ∧ (cEA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cEA (PAM M) a b - 4) % 4 = 3 :=
  rc_code_div_mod (by rw [cEA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 3 (by decide))

/-- The node callback receives p, tag, left child, right child, left result,
right result. For quantifiers the body is on the left. -/
structure Recipe (M : Type) [PAStructure M] [PAModel M] where
  base : PAM M → PAM M → PAM M
  node : PAM M → PAM M → PAM M → PAM M → PAM M → PAM M → PAM M
  dbase : ∀ {k} {p c : (Fin k → PAM M) → PAM M}, PAFunN k p → PAFunN k c →
    PAFunN k (fun xs => base (p xs) (c xs))
  dnode : ∀ {k} {p t l r u v : (Fin k → PAM M) → PAM M},
    PAFunN k p → PAFunN k t → PAFunN k l → PAFunN k r → PAFunN k u → PAFunN k v →
    PAFunN k (fun xs => node (p xs) (t xs) (l xs) (r xs) (u xs) (v xs))

namespace Recipe
variable (F : Recipe M)

def Step (L : A → A → A → Prop) (c p res : A) : Prop :=
  (c < 4 ∧ res = F.base p c) ∨
  (4 ≤ c ∧ ∃ u v : A,
    L (fstC A ((c - 4) / 4)) p u ∧ L (sndC A ((c - 4) / 4)) p v ∧
    res = F.node p ((c - 4) % 4) (fstC A ((c - 4) / 4)) (sndC A ((c - 4) / 4)) u v)

theorem mono {L K : A → A → A → Prop} {c p res : A}
    (hm : ∀ c' p' r', c' < c → L c' p' r' → K c' p' r')
    (hs : F.Step L c p res) : F.Step K c p res := by
  rcases hs with h | ⟨hc, u, v, hu, hv, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨hc, u, v, hm _ _ _ (fstC_sub4_ltR hc) hu, hm _ _ _ (sndC_sub4_ltR hc) hv, hr⟩

theorem stepDef : PADefN 3 (fun xs : Fin 3 → A =>
    let e := mBeta (xs 0) (xs 1) (xs 2)
    F.Step (TreeLookup (xs 0) (xs 1) (xs 2) (entryC e)) (entryC e) (entryArg e) (entryRes e)) := by
  let fe := fun xs : Fin 3 → A => mBeta (xs 0) (xs 1) (xs 2)
  have he : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
  have hc := paFun_entryC he
  have hp := paFun_entryArg he
  have hz := paFun_entryRes he
  have hd := paFun_sub hc (paFun_const 4)
  have hq := paFun_div hd (paFun_const 4)
  have ht := paFun_mod hd (paFun_const 4)
  have hl := rc_paFun_fstC hq
  have hr := rc_paFun_sndC hq
  have h0 := paDef_and (paDef_lt hc (paFun_const 4)) (paDef_eq hz (F.dbase hp hc))
  have h1 := paDef_and (paDef_le (paFun_const 4) hc) (paDef_ex (paDef_ex (paDef_and
    (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
      (paFun_weaken (paFun_weaken (paFun_proj 1)))
      (paFun_weaken (paFun_weaken (paFun_proj 2)))
      (paFun_weaken (paFun_weaken hc)) (paFun_weaken (paFun_weaken hl))
      (paFun_weaken (paFun_weaken hp)) (paFun_proj (Fin.last 3).castSucc))
    (paDef_and
      (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
        (paFun_weaken (paFun_weaken (paFun_proj 1)))
        (paFun_weaken (paFun_weaken (paFun_proj 2)))
        (paFun_weaken (paFun_weaken hc)) (paFun_weaken (paFun_weaken hr))
        (paFun_weaken (paFun_weaken hp)) (paFun_proj (Fin.last 4)))
      (paDef_eq (paFun_weaken (paFun_weaken hz))
        (F.dnode (paFun_weaken (paFun_weaken hp)) (paFun_weaken (paFun_weaken ht))
          (paFun_weaken (paFun_weaken hl)) (paFun_weaken (paFun_weaken hr))
          (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
  exact paDefN_congr (fun xs => by
    dsimp only [Step, fe]
    try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
    try exact Iff.rfl) (paDef_or h0 h1)

def spec : TreeRecSpec M where
  Step := F.Step
  mono := F.mono
  det {L K c p r₁ r₂} hd h1 h2 := by
    rcases h1 with ⟨hs, e⟩ | ⟨hb, u, v, hu, hv, e⟩ <;>
      rcases h2 with ⟨hs', e'⟩ | ⟨hb', u', v', hu', hv', e'⟩
    · exact e.trans e'.symm
    · exact absurd hs (not_lt_of_ge hb')
    · exact absurd hs' (not_lt_of_ge hb)
    · rw [e, e', hd _ _ _ _ (fstC_sub4_ltR hb) hu hu',
        hd _ _ _ _ (sndC_sub4_ltR hb) hv hv']
  def3 := F.stepDef
  step_ex c p ih := by
    by_cases hs : c < 4
    · obtain ⟨n, a, d, r, ht, he, _⟩ :=
        treeTrace_singleton (Step := F.Step) F.mono c p (F.base p c) (Or.inl ⟨hs, rfl⟩)
      exact ⟨n, a, d, r, ht, he⟩
    · have hb := le_of_not_gt hs
      obtain ⟨n₁, a₁, d₁, u, ht₁, he₁⟩ := ih _ (fstC_sub4_ltR hb) p
      obtain ⟨n₂, a₂, d₂, v, ht₂, he₂⟩ := ih _ (sndC_sub4_ltR hb) p
      obtain ⟨n, a, d, r, ht, he, _⟩ :=
        treeTrace_extend2 (Step := F.Step) F.mono ht₁ he₁ ht₂ he₂ c p
          (F.node p ((c - 4) % 4) (fstC A ((c - 4) / 4)) (sndC A ((c - 4) / 4)) u v)
          (fstC_sub4_ltR hb) (sndC_sub4_ltR hb)
          (fun _ l r => Or.inr ⟨hb, u, v, l, r, rfl⟩)
      exact ⟨n, a, d, r, ht, he⟩

def eval (p c : A) : A := F.spec.eval c p

theorem defEval {k} {p c : (Fin k → A) → A} (hp : PAFunN k p) (hc : PAFunN k c) :
    PAFunN k (fun xs => F.eval (p xs) (c xs)) :=
  F.spec.paFun_app hc hp

theorem small (p : A) {c : A} (hs : c < 4) : F.eval p c = F.base p c := by
  have h := F.spec.spec c p
  rcases h with ⟨_, e⟩ | ⟨hb, _⟩
  · exact e
  · exact absurd hs (not_lt_of_ge hb)

theorem large (p : A) {c : A} (hb : 4 ≤ c) :
    F.eval p c = F.node p ((c - 4) % 4)
      (fstC A ((c - 4) / 4)) (sndC A ((c - 4) / 4))
      (F.eval p (fstC A ((c - 4) / 4))) (F.eval p (sndC A ((c - 4) / 4))) := by
  have h := F.spec.spec c p
  rcases h with ⟨hs, _⟩ | ⟨_, u, v, ⟨_, hu⟩, ⟨_, hv⟩, e⟩
  · exact absurd hs (not_lt_of_ge hb)
  · rw [← hu, ← hv] at e
    exact e

theorem imp (p a b : A) : F.eval p (cI a b) = F.node p 0 a b (F.eval p a) (F.eval p b) := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cI a b
  rw [F.large p hc, hq, hr, rc_fstC_pairC, rc_sndC_pairC]

theorem box (p x a : A) : F.eval p (cQ x a) = F.node p 1 a x (F.eval p a) (F.eval p x) := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cQ x a
  rw [F.large p hc, hq, hr, rc_fstC_pairC, rc_sndC_pairC]

theorem mem (p a b : A) : F.eval p (cM a b) = F.node p 2 a b (F.eval p a) (F.eval p b) := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cM a b
  rw [F.large p hc, hq, hr, rc_fstC_pairC, rc_sndC_pairC]

theorem eqn (p a b : A) : F.eval p (cE a b) = F.node p 3 a b (F.eval p a) (F.eval p b) := by
  obtain ⟨hc, hq, hr⟩ := rc_dec_cE a b
  rw [F.large p hc, hq, hr, rc_fstC_pairC, rc_sndC_pairC]

end Recipe
end SPA.Fold
