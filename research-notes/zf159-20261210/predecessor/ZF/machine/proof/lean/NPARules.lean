/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import JCEnumSoundnessBase
import SPAInterface
noncomputable section
namespace NightPA
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
set_option maxHeartbeats 900000


structure Rules (P : A → Prop) : Prop where
  defP : ∀ {k : ℕ} {a : (Fin k → A) → A}, PAFunN k a → PADefN k (fun xs => P (a xs))
  ax0 : P 0
  axA16 : ∀ a d h, P (J168.cAxA16A A a d h)
  axA7 : ∀ a d h u, u ≤ d → P (J168.cAxA7A A a d h u)
  axG : ∀ a d h, a ≠ d → a ≠ h → P (J168.cAxGA A a d h)
  mp : ∀ {a b}, P (cIA A a b) → P a → P b
  gen : ∀ d {a}, P a → P (cQA A d a)

def Induction (P : A → Prop) : Prop :=
  ∀ (Q : A → Prop), Rules Q → ∀ a, P a → Q a

theorem paFun16 {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ J168.cAxA16A (PAM M) (fa xs) (fd xs) (fh xs)) :=
  paFun_cIA (paFun_cQA hd (paFun_cIA (paFun_cIA (paFun_cQA hd hh) ha) ha))
    (paFun_cIA (paFun_cIA (paFun_cQA hd ha) (paFun_cMA hd hd)) hh)

theorem paFunG {k : ℕ} {fa fd fh : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hd : PAFunN k fd) (hh : PAFunN k fh) :
    PAFunN k (fun xs ↦ J168.cAxGA (PAM M) (fa xs) (fd xs) (fh xs)) := by
  have dd := paFun_cMA hd hd
  have da := paFun_cMA hd ha
  have ad := paFun_cMA ha hd
  have ah := paFun_cMA ha hh
  have j := paFun_cIA ad ah
  have v := paFun_cIA ha (paFun_cMA hd hh)
  have vm := paFun_cIA v (paFun_cQA ha v)
  have t34 := paFun_cIA (paFun_cIA j (paFun_cIA (paFun_cIA da (paFun_cMA hh ha)) (paFun_cEA hh hd)))
    (paFun_cEA hh hd)
  have b := paFun_cQA hd (paFun_cIA (paFun_cQA hd (paFun_cIA (paFun_cIA da ha) ha)) ha)
  have y := paFun_cQA hh (paFun_cIA (paFun_cQA hh (paFun_cIA (paFun_cQA ha j) b)) ha)
  have p := paFun_cQA hd (paFun_cIA y da)
  have core := paFun_cQA ha (paFun_cQA hd (paFun_cIA p (paFun_cIA b (paFun_cEA hh hd))))
  exact paFun_cIA (paFun_cIA t34 (paFun_cIA vm core)) dd

theorem S_paDef_isCProofStepA {k : ℕ} {fa fb fi : (Fin k → PAM M) → PAM M}
    (ha : PAFunN k fa) (hb : PAFunN k fb) (hi : PAFunN k fi) :
    PADefN k (fun xs ↦ J168.IsCProofStepA (PAM M) (fa xs) (fb xs) (fi xs)) := by
  have hfs := paFun_mBeta ha hb hi
  have h0 : PADefN k (fun xs ↦ mBeta (fa xs) (fb xs) (fi xs) = 0) :=
    paDef_eq hfs (paFun_const 0)
  have htri : ∀ {g : PAM M → PAM M → PAM M → PAM M},
      (∀ {m : ℕ} {fa' fd' fh' : (Fin m → PAM M) → PAM M},
        PAFunN m fa' → PAFunN m fd' → PAFunN m fh' → PAFunN m (fun xs ↦
          g (fa' xs) (fd' xs) (fh' xs))) →
      PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
        ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ s = g a₀ d₀ h₀) := by
    intro g hg
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        zs (Fin.last k).castSucc.castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 1)).castSucc ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        zs (Fin.last (k + 2)) ≤ mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) ∧
        mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
            (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs)))) =
          g (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k +
            2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw) (paDef_and (paDef_le p2 hsw)
        (paDef_eq hsw (hg p0 p1 p2))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have h16 := htri (g := J168.cAxA16A (PAM M)) (fun h1 h2 h3 ↦ paFun16 h1 h2 h3)
  have h7 : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ u₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ u₀ ≤ d₀ ∧
        s = cAxA7A (PAM M) a₀ d₀ h₀ u₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc.castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2)).castSucc
    have p3 := paFun_proj (M := M) (Fin.last (k + 3))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken (paFun_weaken hfs)))
    have hbdy : PADefN (k + 4) (fun zs : Fin (k + 4) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fb (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
          (fi (Fin.init (Fin.init (Fin.init (Fin.init zs)))))
        zs (Fin.last k).castSucc.castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 2)).castSucc ≤ s ∧
        zs (Fin.last (k + 3)) ≤ zs (Fin.last (k + 1)).castSucc.castSucc ∧
        s = cAxA7A (PAM M) (zs (Fin.last k).castSucc.castSucc.castSucc)
          (zs (Fin.last (k + 1)).castSucc.castSucc) (zs (Fin.last (k + 2)).castSucc)
          (zs (Fin.last (k + 3)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_le p3 p1)
          (paDef_eq hsw (paFun_cAxA7A p0 p1 p2 p3)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex (paDef_ex hbdy))))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hG : PADefN k (fun xs ↦ let s := mBeta (fa xs) (fb xs) (fi xs)
      ∃ a₀ d₀ h₀ : PAM M, a₀ ≤ s ∧ d₀ ≤ s ∧ h₀ ≤ s ∧ a₀ ≠ d₀ ∧ a₀ ≠ h₀ ∧
        s = J168.cAxGA (PAM M) a₀ d₀ h₀) := by
    have p0 := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
    have p1 := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
    have p2 := paFun_proj (M := M) (Fin.last (k + 2))
    have hsw := paFun_weaken (paFun_weaken (paFun_weaken hfs))
    have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
        let s := mBeta (fa (Fin.init (Fin.init (Fin.init zs))))
          (fb (Fin.init (Fin.init (Fin.init zs)))) (fi (Fin.init (Fin.init (Fin.init zs))))
        zs (Fin.last k).castSucc.castSucc ≤ s ∧
        zs (Fin.last (k + 1)).castSucc ≤ s ∧
        zs (Fin.last (k + 2)) ≤ s ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 1)).castSucc ∧
        zs (Fin.last k).castSucc.castSucc ≠ zs (Fin.last (k + 2)) ∧
        s = J168.cAxGA (PAM M) (zs (Fin.last k).castSucc.castSucc) (zs (Fin.last (k + 1)).castSucc)
          (zs (Fin.last (k + 2)))) :=
      paDef_and (paDef_le p0 hsw) (paDef_and (paDef_le p1 hsw)
        (paDef_and (paDef_le p2 hsw) (paDef_and (paDef_not (paDef_eq p0 p1))
          (paDef_and (paDef_not (paDef_eq p0 p2))
            (paDef_eq hsw (paFunG p0 p1 p2))))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hmp : PADefN k (fun xs ↦ ∃ j₁ j₂ : PAM M, j₁ < fi xs ∧ j₂ < fi xs ∧
      mBeta (fa xs) (fb xs) j₁ =
        cIA (PAM M) (mBeta (fa xs) (fb xs) j₂) (mBeta (fa xs) (fb xs) (fi xs))) := by
    have pj1 := paFun_proj (M := M) (Fin.last k).castSucc
    have pj2 := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) < fi (Fin.init (Fin.init zs)) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs))) (zs (Fin.last k).castSucc)
          =
          cIA (PAM M) (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (zs (Fin.last (k + 1))))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (fi (Fin.init (Fin.init zs))))) :=
      paDef_and (paDef_lt pj1 hfi2) (paDef_and (paDef_lt pj2 hfi2)
        (paDef_eq (paFun_mBeta hfa2 hfb2 pj1) (paFun_cIA (paFun_mBeta hfa2 hfb2 pj2) hfs2)))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  have hgen : PADefN k (fun xs ↦ ∃ j d₀ : PAM M, j < fi xs ∧
      d₀ ≤ mBeta (fa xs) (fb xs) (fi xs) ∧
      mBeta (fa xs) (fb xs) (fi xs) = cQA (PAM M) d₀ (mBeta (fa xs) (fb xs) j)) := by
    have pj := paFun_proj (M := M) (Fin.last k).castSucc
    have pd := paFun_proj (M := M) (Fin.last (k + 1))
    have hfa2 := paFun_weaken (paFun_weaken ha)
    have hfb2 := paFun_weaken (paFun_weaken hb)
    have hfi2 := paFun_weaken (paFun_weaken hi)
    have hfs2 := paFun_weaken (paFun_weaken hfs)
    have hbdy : PADefN (k + 2) (fun zs : Fin (k + 2) → PAM M ↦
        zs (Fin.last k).castSucc < fi (Fin.init (Fin.init zs)) ∧
        zs (Fin.last (k + 1)) ≤
          mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
            (fi (Fin.init (Fin.init zs))) ∧
        mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
          (fi (Fin.init (Fin.init zs))) =
          cQA (PAM M) (zs (Fin.last (k + 1)))
            (mBeta (fa (Fin.init (Fin.init zs))) (fb (Fin.init (Fin.init zs)))
              (zs (Fin.last k).castSucc))) :=
      paDef_and (paDef_lt pj hfi2) (paDef_and (paDef_le pd hfs2)
        (paDef_eq hfs2 (paFun_cQA pd (paFun_mBeta hfa2 hfb2 pj))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex hbdy))
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  refine paDefN_congr (fun xs ↦ ?_)
    (paDef_or h0 (paDef_or h16 (paDef_or h7 (paDef_or hG
      (paDef_or hmp hgen)))))
  simp only [J168.IsCProofStepA, betaA_pam_eq, zeroA_pam, leA_pam_iff, ltA_pam_iff]
  exact Iff.rfl

theorem S_paDef_cProofA {k : ℕ} {fw : (Fin k → PAM M) → PAM M} (hw : PAFunN k fw) :
    PADefN k (fun xs ↦ J168.CProofA (PAM M) (fw xs)) := by
  have pLen := paFun_proj (M := M) (Fin.last k).castSucc.castSucc
  have pa := paFun_proj (M := M) (Fin.last (k + 1)).castSucc
  have pb := paFun_proj (M := M) (Fin.last (k + 2))
  have pi := paFun_proj (M := M) (Fin.last (k + 3))
  have hsteps : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      ∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        J168.IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) := by
    refine paDefN_congr (fun zs ↦ ?_)
      (paDef_all (paDef_imp (paDef_le pi (paFun_weaken pLen))
        (S_paDef_isCProofStepA (paFun_weaken pa) (paFun_weaken pb) pi)))
    simp only [Fin.snoc_last, Fin.init_snoc]
  have hbdy : PADefN (k + 3) (fun zs : Fin (k + 3) → PAM M ↦
      (∀ i : PAM M, i ≤ zs (Fin.last k).castSucc.castSucc →
        J168.IsCProofStepA (PAM M) (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2))) i) ∧
      mBeta (zs (Fin.last (k + 1)).castSucc) (zs (Fin.last (k + 2)))
          (zs (Fin.last k).castSucc.castSucc) = fw (Fin.init (Fin.init (Fin.init zs)))) :=
    paDef_and hsteps (paDef_eq (paFun_mBeta pa pb pLen) (paFun_weaken (paFun_weaken
      (paFun_weaken hw))))
  refine paDefN_congr (fun xs ↦ ?_) (paDef_ex (paDef_ex (paDef_ex hbdy)))
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
  constructor
  · rintro ⟨len, a, b, hs, he⟩
    refine ⟨cPairA (PAM M) len (cPairA (PAM M) a b), ?_, ?_⟩
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, leA_pam_iff] at hs ⊢
      exact hs
    · simp only [cFstA, cSndA, pa_cUnpair_cPair pam_models_PA, betaA_pam_eq] at he ⊢
      exact he
  · rintro ⟨n, hs, he⟩
    refine ⟨cFstA (PAM M) n, cFstA (PAM M) (cSndA (PAM M) n), cSndA (PAM M) (cSndA (PAM M) n), ?_,
      ?_⟩
    · simpa [leA_pam_iff] using hs
    · simpa [betaA_pam_eq] using he

/-! ### Base Rules & Łukasiewicz Propositional Combinators in `J168.CProofA (PAM M)` -/

theorem S_cProof_zero : J168.CProofA (PAM M) (0 : PAM M) := by
  simpa [zeroA_pam] using J168.cProofA_zero (pam_models_PA (M := M))

theorem S_cProof_axA16 (a d h : PAM M) : J168.CProofA (PAM M) (J168.cAxA16A (PAM M) a d h) :=
  J168.cProofA_axA16 pam_models_PA a d h

theorem S_cProof_axA7 (a d h u : PAM M) (hu : u ≤ d) : J168.CProofA (PAM M) (cAxA7A (PAM M) a d h u) :=
  J168.cProofA_axA7 pam_models_PA ((leA_pam_iff u d).mpr hu)

theorem S_cProof_axG (a d h : PAM M) (had : a ≠ d) (hah : a ≠ h) :
    J168.CProofA (PAM M) (J168.cAxGA (PAM M) a d h) :=
  J168.cProofA_axG pam_models_PA had hah

theorem S_cProof_mp {a b : PAM M} (hab : J168.CProofA (PAM M) (cIA (PAM M) a b)) (ha : J168.CProofA (PAM M) a) :
    J168.CProofA (PAM M) b :=
  J168.cProofA_mp pam_models_PA hab ha

theorem S_cProof_gen (d : PAM M) {a : PAM M} (ha : J168.CProofA (PAM M) a) :
    J168.CProofA (PAM M) (cQA (PAM M) d a) :=
  J168.cProofA_gen pam_models_PA d ha

theorem newRules : Rules (J168.CProofA A) where
  defP := S_paDef_cProofA
  ax0 := S_cProof_zero
  axA16 := S_cProof_axA16
  axA7 := S_cProof_axA7
  axG := S_cProof_axG
  mp := S_cProof_mp
  gen := S_cProof_gen

theorem newInduction : Induction (J168.CProofA A) := by
  intro Q r φ h
  obtain ⟨n,hsteps,he⟩ := h
  let len := cFstA A n
  let a := cFstA A (cSndA A n)
  let b := cSndA A (cSndA A n)
  have hbeta : PAFunN 1 (fun xs : Fin 1 → A => betaA A a b (xs 0)) :=
    paFunN_congr (fun xs => (betaA_pam_eq a b (xs 0)).symm)
      (paFun_mBeta (paFun_const a) (paFun_const b) (paFun_proj (0 : Fin 1)))
  have hdef : PADef1 (fun i : A => i ≤ len → Q (betaA A a b i)) :=
    paDef_imp (paDef_le (paFun_proj (0 : Fin 1)) (paFun_const len)) (r.defP hbeta)
  rw [←he]
  refine strong_ind1 hdef (fun i ih hi => ?_) len le_rfl
  have step : J168.IsCProofStepA A a b i := hsteps i ((leA_pam_iff _ _).mpr hi)
  have prev : ∀ j, ltA A j i → Q (betaA A a b j) := by
    intro j hj
    have hj' := (ltA_pam_iff _ _).mp hj
    exact ih j hj' (le_trans (le_of_lt hj') hi)
  rcases step with hz | ⟨u,v,w,_,_,_,e⟩ |
    ⟨u,v,w,t,_,_,_,ht,e⟩ | ⟨u,v,w,_,_,_,hv,hw,e⟩ | ⟨j,k,hj,hk,e⟩ | ⟨j,d,hj,_,e⟩
  · rw [hz, zeroA_pam]; exact r.ax0
  · rw [e]; exact r.axA16 _ _ _
  · rw [e]; exact r.axA7 _ _ _ _ ((leA_pam_iff _ _).mp ht)
  · rw [e]
    exact r.axG u v w hv hw
  · have g := prev j hj
    rw [e] at g
    exact r.mp g (prev k hk)
  · rw [e]; exact r.gen d (prev j hj)

theorem fullA7 (a d h u : A) : J168.CProofA A (J168.cAxA7A A a d h u) :=
  J168.cProofA_axA7_any pam_models_PA a d h u

#print axioms newRules
#print axioms newInduction
#print axioms fullA7
end NightPA
