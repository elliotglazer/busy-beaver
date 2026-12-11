/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Adapted from the TreeRecSpec example in Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertBase.
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the donor file LICENSE.
-/
import SPAInterface
noncomputable section
namespace SPA.Recode
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "iC" => cIA A
local notation "qC" => cQA A
local notation "mC" => cMA A
local notation "eC" => cEA A
set_option maxHeartbeats 1000000
theorem rc_fstC_pam_eq (z : PAM M) : fstC (PAM M) z = (mUnpair z).2 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).2

theorem rc_sndC_pam_eq (z : PAM M) : sndC (PAM M) z = (mUnpair z).1 := by
  have hre : pairC (PAM M) (fstC (PAM M) z) (sndC (PAM M) z) = z :=
    pa_pairC_unpairC pam_models_PA z
  rw [pairC_pam_eq] at hre
  have heq : mPair (sndC (PAM M) z) (fstC (PAM M) z) = mPair (mUnpair z).1 (mUnpair z).2 :=
    hre.trans (mPair_mUnpair z).symm
  exact (mPair_injective heq).1

theorem rc_paFun_fstC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ fstC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_fstC_pam_eq (f xs)).symm) (paFun_mUnpair_snd hf)

theorem rc_paFun_sndC {k : ℕ} {f : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) :
    PAFunN k (fun xs ↦ sndC (PAM M) (f xs)) :=
  paFunN_congr (fun xs ↦ (rc_sndC_pam_eq (f xs)).symm) (paFun_mUnpair_fst hf)

theorem rc_fstC_pairC (x y : PAM M) : fstC (PAM M) (pairC (PAM M) x y) = x :=
  pa_fstC_pairC pam_models_PA x y

theorem rc_sndC_pairC (x y : PAM M) : sndC (PAM M) (pairC (PAM M) x y) = y :=
  pa_sndC_pairC pam_models_PA x y

theorem rc_code_div_mod {c p r : PAM M} (hc : c = 4 * p + r + 4) (hr : r < 4) :
    4 ≤ c ∧ (c - 4) / 4 = p ∧ (c - 4) % 4 = r := by
  subst hc
  refine ⟨le_of_le_of_eq (le_add_right_pam 4 (4 * p + r)) (add_comm _ _), ?_⟩
  rw [add_sub_cancel_right_pam]
  exact (div_mod_eq_iff (a := 4 * p + r) (b := 4) (q := p) (r := r) hr).mpr rfl

theorem rc_lt4 (n : ℕ) (h : n < 4) : ((n : ℕ) : PAM M) < 4 := by
  simpa using natCast_lt_iff (M := M).mpr h

theorem rc_dec_cI (a b : PAM M) :
    4 ≤ cIA (PAM M) a b ∧ (cIA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cIA (PAM M) a b - 4) % 4 = 0 :=
  rc_code_div_mod (by rw [cIA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 0 (by decide))

theorem rc_dec_cQ (x a : PAM M) :
    4 ≤ cQA (PAM M) x a ∧ (cQA (PAM M) x a - 4) / 4 = pairC (PAM M) a x ∧
      (cQA (PAM M) x a - 4) % 4 = 1 :=
  rc_code_div_mod (by rw [cQA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 1 (by decide))

theorem rc_dec_cM (a b : PAM M) :
    4 ≤ cMA (PAM M) a b ∧ (cMA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cMA (PAM M) a b - 4) % 4 = 2 :=
  rc_code_div_mod (by rw [cMA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 2 (by decide))

theorem rc_dec_cE (a b : PAM M) :
    4 ≤ cEA (PAM M) a b ∧ (cEA (PAM M) a b - 4) / 4 = pairC (PAM M) a b ∧
      (cEA (PAM M) a b - 4) % 4 = 3 :=
  rc_code_div_mod (by rw [cEA_pam_eqR]; ring) (by simpa using rc_lt4 (M := M) 3 (by decide))

theorem pne_nat' {a b : ℕ} (h : a ≠ b) : ((a : ℕ) : PAM M) ≠ ((b : ℕ) : PAM M) :=
  fun e ↦ h (natCast_inj_pam.mp e)

theorem pne01' : (0 : PAM M) ≠ 1 := by
  simpa only [Nat.cast_zero, Nat.cast_one] using pne_nat' (M := M) (by decide : 0 ≠ 1)
theorem pne02' : (0 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 2)
theorem pne03' : (0 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 0 ≠ 3)
theorem pne12' : (1 : PAM M) ≠ 2 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 2)
theorem pne13' : (1 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 1 ≠ 3)
theorem pne23' : (2 : PAM M) ≠ 3 := by
  simpa only [Nat.cast_ofNat] using pne_nat' (M := M) (by decide : 2 ≠ 3)

def atom (c : A) := if c = 0 then 0 else if c = 1 then qC 3 (cFA A) else if c = 2 then cFA A else qC 3 0

def dTag (x y : A) := qC 3
  (iC (qC 1 (iC (mC 1 y) (mC 1 x))) (iC (qC 1 (iC (mC y 1) (mC x 1))) (cFA A)))

def mTag (x : A) := qC 3 (iC (mC 1 x) (mC 1 x))

def join (t x y a b : A) :=
  if t = 0 then iC a b else if t = 1 then qC b a else if t = 2 then
    (if x = y then mTag a else mC a b) else dTag a b

theorem fa {k : ℕ} {c : (Fin k → A) → A} (hc : PAFunN k c) :
    PAFunN k (fun xs ↦ atom (c xs)) :=
  paFun_ite (paDef_eq hc (paFun_const 0)) (paFun_const 0)
    (paFun_ite (paDef_eq hc (paFun_const 1)) (paFun_cQA (paFun_const 3) (paFun_cFA _))
      (paFun_ite (paDef_eq hc (paFun_const 2)) (paFun_cFA _) (paFun_cQA (paFun_const 3) (paFun_const 0))))

theorem fj {k : ℕ} {t x y a b : (Fin k → A) → A}
    (ht : PAFunN k t) (hx : PAFunN k x) (hy : PAFunN k y) (ha : PAFunN k a) (hb : PAFunN k b) :
    PAFunN k (fun xs ↦ join (t xs) (x xs) (y xs) (a xs) (b xs)) :=
  paFun_ite (paDef_eq ht (paFun_const 0)) (paFun_cIA ha hb)
    (paFun_ite (paDef_eq ht (paFun_const 1)) (paFun_cQA hb ha)
      (paFun_ite (paDef_eq ht (paFun_const 2))
        (paFun_ite (paDef_eq hx hy)
          (paFun_cQA (paFun_const 3) (paFun_cIA (paFun_cMA (paFun_const 1) ha) (paFun_cMA (paFun_const 1) ha)))
          (paFun_cMA ha hb))
        (paFun_cQA (paFun_const 3)
          (paFun_cIA (paFun_cQA (paFun_const 1) (paFun_cIA (paFun_cMA (paFun_const 1) hb)
            (paFun_cMA (paFun_const 1) ha))) (paFun_cIA (paFun_cQA (paFun_const 1)
            (paFun_cIA (paFun_cMA hb (paFun_const 1)) (paFun_cMA ha (paFun_const 1)))) (paFun_cFA _))))))

def step (L : A → A → A → Prop) (c _arg res : A) : Prop :=
  (c < 4 ∧ res = atom c) ∨
  (4 ≤ c ∧ ∃ a b : A, L (fstC A ((c - 4)/4)) 0 a ∧ L (sndC A ((c - 4)/4)) 0 b ∧
    res = join ((c-4)%4) (fstC A ((c-4)/4)) (sndC A ((c-4)/4)) a b)

theorem mono {L₁ L₂ : A → A → A → Prop} {c arg res : A}
    (hm : ∀ c' arg' res', c' < c → L₁ c' arg' res' → L₂ c' arg' res')
    (h : step L₁ c arg res) : step L₂ c arg res := by
  rcases h with h0 | ⟨hc,a,b,l,r,e⟩
  · exact Or.inl h0
  · exact Or.inr ⟨hc,a,b,hm _ _ _ (fstC_sub4_ltR hc) l,hm _ _ _ (sndC_sub4_ltR hc) r,e⟩

def spec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := step
  mono := mono
  det {L₁ L₂ c arg r₁ r₂} hdet hs1 hs2 := by
    rcases hs1 with ⟨h,e⟩ | ⟨h,a,b,l,r,e⟩ <;> rcases hs2 with ⟨g,d⟩ | ⟨g,x,y,i,j,d⟩
    · exact e.trans d.symm
    · exact absurd h (not_lt_of_ge g)
    · exact absurd g (not_lt_of_ge h)
    · rw [e,d,hdet _ _ _ _ (fstC_sub4_ltR h) l i,hdet _ _ _ _ (sndC_sub4_ltR h) r j]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_fstC hdiv
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := rc_paFun_sndC hdiv
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)

    have hd0 := paDef_and (paDef_lt hfc (paFun_const 4)) (paDef_eq hfr (fa hfc))
    have hd1 := paDef_and hcpos
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (fj (paFun_weaken (paFun_weaken hmod)) (paFun_weaken (paFun_weaken hp1))
                (paFun_weaken (paFun_weaken hp2)) (paFun_proj (Fin.last 3).castSucc)
                (paFun_proj (Fin.last 4))))))))
    exact paDefN_congr (fun xs ↦ by
      dsimp only [step, fe]
      try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]; try exact Iff.rfl)
      (paDef_or hd0 hd1)
  step_ex c arg ih := by
    by_cases hc : c < 4
    · obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_singleton (Step := step) mono c arg (atom c) (Or.inl ⟨hc,rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · have g := le_of_not_gt hc
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih _ (fstC_sub4_ltR g) 0
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih _ (sndC_sub4_ltR g) 0
      obtain ⟨n, a, d, res, htr, hb, _⟩ :=
        treeTrace_extend2 (Step := step) mono ht1 hl1 ht2 hl2 c arg
          (join ((c-4)%4) (fstC (PAM M) ((c-4)/4)) (sndC (PAM M) ((c-4)/4)) r1 r2)
          (fstC_sub4_ltR g) (sndC_sub4_ltR g)
          (fun _ l1 l2 ↦ Or.inr ⟨g,r1,r2,l1,l2,rfl⟩)
      exact ⟨n,a,d,res,htr,hb⟩

def f (x : A) := (spec M).eval x 0

theorem ff {k : ℕ} {x : (Fin k → A) → A} (h : PAFunN k x) :
    PAFunN k (fun xs ↦ f (x xs)) := (spec M).paFun_app h (paFun_const 0)

theorem small {c : A} (h : c < 4) : f c = atom c := by
  have g := (spec M).spec c 0
  unfold f
  rcases g with ⟨_,e⟩ | ⟨g,_⟩
  · exact e
  · exact absurd h (not_lt_of_ge g)

theorem big {c : A} (h : 4 ≤ c) :
    f c = join ((c-4)%4) (fstC A ((c-4)/4)) (sndC A ((c-4)/4))
      (f (fstC A ((c-4)/4))) (f (sndC A ((c-4)/4))) := by
  have g := (spec M).spec c 0
  unfold f at *
  rcases g with ⟨g,_⟩ | ⟨_,a,b,⟨_,i⟩,⟨_,j⟩,e⟩
  · exact absurd g (not_lt_of_ge h)
  · rw [e,i,j]

theorem f0 : f (0 : A) = 0 := by
  rw [small (by simpa using rc_lt4 (M:=M) 0 (by decide))]
  simp [atom]
theorem f1 : f (1 : A) = qC 3 (cFA A) := by
  rw [small (by simpa using rc_lt4 (M:=M) 1 (by decide))]
  simp [atom,Ne.symm pne01']
theorem f2 : f (2 : A) = 2 := by
  rw [small (by simpa using rc_lt4 (M:=M) 2 (by decide))]
  simp only [atom,ite_eq_right (Ne.symm pne02'),ite_eq_right (Ne.symm pne12'),ite_true,ite_eq_left rfl,cFA_pam_eqR]
theorem f3 : f (3 : A) = qC 3 0 := by
  rw [small (by simpa using rc_lt4 (M:=M) 3 (by decide))]
  simp only [atom,ite_eq_right (Ne.symm pne03'),ite_eq_right (Ne.symm pne13'),ite_eq_right (Ne.symm pne23')]

theorem fI (a b : A) : f (iC a b) = iC (f a) (f b) := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cI a b
  rw [big hc,hr,hq,rc_fstC_pairC,rc_sndC_pairC]
  simp only [join,ite_true,ite_eq_right (Ne.symm pne01'),ite_eq_right (Ne.symm pne02'),
    ite_eq_right (Ne.symm pne12'),ite_eq_right (Ne.symm pne03'),ite_eq_right (Ne.symm pne13'),
    ite_eq_right (Ne.symm pne23')]

theorem fQ (a b : A) : f (qC a b) = qC (f a) (f b) := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cQ a b
  rw [big hc,hr,hq,rc_fstC_pairC,rc_sndC_pairC]
  simp only [join,ite_true,ite_eq_right (Ne.symm pne01'),ite_eq_right (Ne.symm pne02'),
    ite_eq_right (Ne.symm pne12'),ite_eq_right (Ne.symm pne03'),ite_eq_right (Ne.symm pne13'),
    ite_eq_right (Ne.symm pne23')]

theorem fM (a b : A) : f (mC a b) = if a=b then mTag (f a) else mC (f a) (f b) := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cM a b
  rw [big hc,hr,hq,rc_fstC_pairC,rc_sndC_pairC]
  simp only [join,ite_true,ite_eq_right (Ne.symm pne01'),ite_eq_right (Ne.symm pne02'),
    ite_eq_right (Ne.symm pne12'),ite_eq_right (Ne.symm pne03'),ite_eq_right (Ne.symm pne13'),
    ite_eq_right (Ne.symm pne23')]

theorem fE (a b : A) : f (eC a b) = dTag (f a) (f b) := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cE a b
  rw [big hc,hr,hq,rc_fstC_pairC,rc_sndC_pairC]
  simp only [join,ite_true,ite_eq_right (Ne.symm pne01'),ite_eq_right (Ne.symm pne02'),
    ite_eq_right (Ne.symm pne12'),ite_eq_right (Ne.symm pne03'),ite_eq_right (Ne.symm pne13'),
    ite_eq_right (Ne.symm pne23')]

#print axioms fE
end SPA.Recode
