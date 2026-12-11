/- Portions adapted from Cryptids/Zf173/Core/CProofArith.lean for the changed startup proof.
   Copyright (c) 2026 Google LLC. All rights reserved.
   Released under Apache 2.0. See LICENSE. -/
module
public import JCProofArith

/- The ten initial positive or reload steps before the proof invariant is available.
   All computations occur in A, including the large first axiom stack. -/
@[expose] public section
namespace ZfcIndependentTm.Sigma1.J168
open FirstOrder FirstOrder.Language

noncomputable def cColdStoreA (A : Type) [L_arith.Structure A] : CStoreA A :=
  ⟨zeroA A,ofNatA A 4,⟨ofNatA A 2,ofNatA A 6,zeroA A,zeroA A⟩⟩

theorem cColdStoreA_eq (A : Type) [L_arith.Structure A] :
    cColdStoreA A = ⟨zeroA A,ofNatA A 4,⟨ofNatA A 2,ofNatA A 6,zeroA A,zeroA A⟩⟩ := rfl

def ArithCColdHalts (A : Type) [L_arith.Structure A] : Prop :=
  ∃ (k a b : A) (s : CStoreA A),
    ArithCEnumReaches A k a b (cColdStoreA A) s ∧ cEnumStepA A s = none

noncomputable def cColdStateA (A : Type) [L_arith.Structure A] (i : ℕ) : CStoreA A :=
  let z := zeroA A
  let n := ofNatA A
  let x := cAxA16SwA A z z z
  let k := cAxA7SwA A z z z z
  let q := cQSwA A z z
  let w1 := pairC A (n 3) z
  let w2 := pairC A (n 2) w1
  let w3 := pairC A q w2
  let w4 := pairC A k w3
  match i with
  | 0 => cColdStoreA A
  | 1 => ⟨n 1,z,⟨z,w4,z,x⟩⟩
  | 2 => ⟨n 1,n 1,⟨x,w3,z,k⟩⟩
  | 3 => ⟨n 2,z,⟨k,w2,z,q⟩⟩
  | 4 => ⟨n 2,n 2,⟨q,w1,z,n 2⟩⟩
  | 5 => ⟨n 3,z,⟨z,z,z,n 3⟩⟩
  | 6 => ⟨n 3,n 3,⟨n 3,z,z,z⟩⟩
  | 7 => ⟨n 4,n 1,⟨z,z,z,z⟩⟩
  | 8 => ⟨n 5,z,⟨z,z,z,z⟩⟩
  | 9 => ⟨n 5,n 5,⟨z,z,z,z⟩⟩
  | _ => cInitStoreA A

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private def coldTri : ℕ → ℕ
  | 0 => 0
  | n+1 => coldTri n + (n+1)

private theorem cold_tri (n : ℕ) :
    triA A (ofNatA A n) = ofNatA A (coldTri n) := by
  induction n with
  | zero => exact pa_tri_zero hPA
  | succ n ih =>
    rw [pa_ofNat_succ,pa_tri_succ hPA,ih]
    exact pa_ofNat_add hPA _ (n+1)

private theorem cold_pair (n m : ℕ) :
    pairC A (ofNatA A n) (ofNatA A m) = ofNatA A (coldTri (m+n)+m) := by
  unfold pairC cPairA
  rw [pa_ofNat_add hPA,cold_tri hPA,pa_ofNat_add hPA]

private theorem cold_p00 : pairC A (zeroA A) (zeroA A) = zeroA A := cold_pair hPA 0 0

private theorem cold_imp_ne {x y : A} : cISwA A x y ≠ zeroA A := by
  unfold cISwA
  rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl,pa_add_succ hPA]
  exact pa_succ_ne_zero hPA _

private theorem cold_two_ne (t : A) : ofNatA A 2 ≠ cISwA A t (zeroA A) := by
  intro he
  have h : leA A (ofNatA A 4) (cISwA A t (zeroA A)) := pa_le_add_self_left hPA _ _
  rw [← he] at h
  exact (by decide : ¬ 4 ≤ 2) ((pa_ofNat_le_iff hPA).mp h)

private theorem cold_imp_L (x y h : A) : addA A (cISwA A x y) h ≠ ofNatA A 1 :=
  pa_ge_four_ne_one hPA (pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_right _ _))

private theorem cold_imp_R (x y t : A) : addA A t (cISwA A x y) ≠ ofNatA A 1 :=
  pa_ge_four_ne_one hPA (pa_le_trans hPA (pa_le_add_self_left hPA _ _) (pa_le_add_self_left hPA _ _))

private theorem cold_zeros : addA A (zeroA A) (zeroA A) ≠ ofNatA A 1 := by
  rw [pa_zero_add hPA]
  exact Ne.symm (pa_succ_ne_zero hPA (zeroA A))

private theorem cold_pos {n p r : A} {m m' : CMemA A}
    (hc : cStepPlA A p m = some (r,m')) :
    cEnumStepA A ⟨n,succA A p,m⟩ = some ⟨succA A n,r,m'⟩ := by
  simp [cEnumStepA,pa_succ_ne_zero hPA,pa_sub_succ_one hPA,hc]

private theorem cold_reload (n t w x h : A) (hne : addA A t h ≠ ofNatA A 1) :
    cEnumStepA A ⟨n,zeroA A,⟨t,pairC A x w,zeroA A,h⟩⟩ = some ⟨n,n,⟨h,w,zeroA A,x⟩⟩ := by
  have hd : cDecodeStepA A (pairC A (zeroA A) n) = (.shift,n) := pa_cDecodeStepA_wordShift hPA n
  simp [cEnumStepA,cStepPlA,hd,cStepCmdA,hne,pa_fstC_pairC hPA,pa_sndC_pairC hPA]

private theorem cold_shift (n p r t w x h : A)
    (hp : p = succA A (cWordShiftA A r)) (hne : addA A t h ≠ ofNatA A 1) :
    cEnumStepA A ⟨n,p,⟨t,pairC A x w,zeroA A,h⟩⟩ = some ⟨succA A n,r,⟨h,w,zeroA A,x⟩⟩ := by
  rw [hp]
  apply cold_pos hPA
  simp [cStepPlA,pa_cDecodeStepA_wordShift hPA,cStepCmdA,hne,pa_fstC_pairC hPA,pa_sndC_pairC hPA]

private theorem cold_mp (n p x t w z h : A) (hp : p = succA A (cWordMpA A x (zeroA A)))
    (hne : h ≠ cISwA A t x) :
    cEnumStepA A ⟨n,p,⟨t,pairC A z w,zeroA A,h⟩⟩ =
      some ⟨succA A n,zeroA A,⟨zeroA A,w,x,z⟩⟩ := by
  rw [hp]
  apply cold_pos hPA
  unfold cStepPlA
  dsimp only
  rw [pa_cDecodeStepA_wordMp hPA]
  simp only [cStepCmdA]
  rw [pa_zero_add hPA,ite_eq_right hne]
  simp only [pa_fstC_pairC hPA,pa_sndC_pairC hPA]

private theorem cold_one : ofNatA A 1 = succA A (cWordShiftA A (zeroA A)) := by
  unfold cWordShiftA
  rw [cold_p00 hPA]; rfl

theorem coldStep0 : cEnumStepA A (cColdStateA A 0) = some (cColdStateA A 1) := by
  let z := zeroA A
  have hp : ofNatA A 4 = succA A (cWordAxA A z z z (pairC A z z)) := by
    unfold cWordAxA z
    rw [cold_p00 hPA,cold_p00 hPA,cold_p00 hPA,pa_zero_add hPA]
    exact (congrArg (succA A) (cold_pair hPA 2 0)).symm
  have hw : ofNatA A 6 = pairC A (ofNatA A 3) z := (cold_pair hPA 3 0).symm
  change cEnumStepA A ⟨z,ofNatA A 4,⟨ofNatA A 2,ofNatA A 6,z,z⟩⟩ = _
  rw [hp,hw]
  simp only [cColdStateA]
  apply cold_pos hPA
  unfold cStepPlA
  dsimp only
  rw [pa_cDecodeStepA_wordAx hPA]
  simp only [cStepCmdA,z]
  rw [pa_zero_add hPA,ite_eq_left rfl]
  simp only [pa_fstC_pairC hPA,pa_sndC_pairC hPA]

theorem coldStep1 : cEnumStepA A (cColdStateA A 1) = some (cColdStateA A 2) :=
  cold_reload hPA _ _ _ _ _ (cold_imp_R hPA _ _ _)

theorem coldStep2 : cEnumStepA A (cColdStateA A 2) = some (cColdStateA A 3) :=
  cold_shift hPA _ _ _ _ _ _ _ (cold_one hPA) (cold_imp_L hPA _ _ _)

theorem coldStep3 : cEnumStepA A (cColdStateA A 3) = some (cColdStateA A 4) :=
  cold_reload hPA _ _ _ _ _ (cold_imp_L hPA _ _ _)

theorem coldStep4 : cEnumStepA A (cColdStateA A 4) = some (cColdStateA A 5) := by
  have hp : ofNatA A 2 = succA A (cWordMpA A (zeroA A) (zeroA A)) := by
    unfold cWordMpA
    rw [cold_p00 hPA]
    exact (congrArg (succA A) (cold_pair hPA 1 0)).symm
  exact cold_mp hPA _ _ _ _ _ _ _ hp (cold_two_ne hPA _)

theorem coldStep5 : cEnumStepA A (cColdStateA A 5) = some (cColdStateA A 6) := by
  have hn := pa_ge_two_ne_one hPA (pa_le_trans hPA
    ((pa_ofNat_le_iff hPA).mpr (by decide : 2 ≤ 3))
    (pa_le_add_self_left hPA (zeroA A) (ofNatA A 3)))
  have h := cold_reload hPA (ofNatA A 3) _ (zeroA A) (zeroA A) _ hn
  rw [cold_p00 hPA] at h
  exact h

theorem coldStep6 : cEnumStepA A (cColdStateA A 6) = some (cColdStateA A 7) := by
  have hp : ofNatA A 3 = succA A (cWordShiftA A (ofNatA A 1)) :=
    (congrArg (succA A) (cold_pair hPA 0 1)).symm
  have hn := pa_ge_two_ne_one hPA (pa_le_trans hPA
    ((pa_ofNat_le_iff hPA).mpr (by decide : 2 ≤ 3))
    (pa_le_add_self_right (ofNatA A 3) (zeroA A)))
  have h := cold_shift hPA (ofNatA A 3) _ _ _ (zeroA A) (zeroA A) _ hp hn
  rw [cold_p00 hPA] at h
  exact h

theorem coldStep7 : cEnumStepA A (cColdStateA A 7) = some (cColdStateA A 8) := by
  have h := cold_shift hPA (ofNatA A 4) _ _ _ (zeroA A) (zeroA A) _ (cold_one hPA) (cold_zeros hPA)
  rw [cold_p00 hPA] at h
  exact h

theorem coldStep8 : cEnumStepA A (cColdStateA A 8) = some (cColdStateA A 9) := by
  have h := cold_reload hPA (ofNatA A 5) _ (zeroA A) (zeroA A) _ (cold_zeros hPA)
  rw [cold_p00 hPA] at h
  exact h

theorem coldStep9 : cEnumStepA A (cColdStateA A 9) = some (cColdStateA A 10) := by
  have hp : ofNatA A 5 = succA A (cWordMpA A (ofNatA A 1) (zeroA A)) := by
    unfold cWordMpA
    have h : pairC A (ofNatA A 1) (zeroA A) = ofNatA A 1 := cold_pair hPA 1 0
    rw [h]
    exact (congrArg (succA A) (cold_pair hPA 1 1)).symm
  have h := cold_mp hPA (ofNatA A 5) _ _ (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    hp (Ne.symm (cold_imp_ne hPA))
  rw [cold_p00 hPA] at h
  exact h

private def ColdPath (A : Type) [L_arith.Structure A] (n : ℕ) (s t : CStoreA A) : Prop :=
  (∃ a b, ArithCEnumReaches A (ofNatA A n) a b s t) ∧
  (∀ {k a b : A} {u : CStoreA A}, ArithCEnumReaches A k a b s u → cEnumStepA A u = none →
    ∃ r c d, k = addA A (ofNatA A n) r ∧ ArithCEnumReaches A r c d t u)

private theorem cold_single {s t : CStoreA A} (he : cEnumStepA A s = some t) :
    ColdPath A 1 s t := by
  refine ⟨arithCEnumStep_single_step hPA he,?_⟩
  intro k a b u hr hu
  rcases pa_cases hPA k with rfl | ⟨k',rfl⟩
  · have hh := pa_encodeCStoreA_inj hPA (hr.1.symm.trans hr.2.2)
    rw [hh,hu] at he
    cases he
  have hfirst := hr.2.1 _ (show ltA A (zeroA A) (succA A k') from ⟨k',pa_zero_add hPA _⟩)
  unfold ArithCEnumStepCode at hfirst
  rw [hr.1,pa_decodeCStoreA_encode hPA,he] at hfirst
  have hnext : betaA A a b (succA A (zeroA A)) = encodeCStoreA A t := by
    rw [Option.some.inj hfirst,pa_encodeCStoreA_decode hPA]
  have hP : Definable1 A (fun j => ∃ a' b' : A,
      ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i)) := by
    have h_b :=
      pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) DefinableFun1.succ
    have h_mod2 := pa_definableFun2_mod hPA
    let fa : A → A := fun u => cFstA A (cSndA A u)
    let fb : A → A := fun u => cSndA A (cSndA A u)
    have hfa : DefinableFun1 A fa := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfb : DefinableFun1 A fb := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have hbeta_u_i : DefinableFun2 A (fun u i => betaA A (fa u) (fb u) i) := by
      have heq : (fun u i => betaA A (fa u) (fb u) i) =
          (fun u i => modA A (fa u) (addA A (ofNatA A 1) (mulA A (succA A i) (fb u)))) := by
        funext u i; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
      rw [heq]
      exact DefinableFun2.app2 h_mod2 (DefinableFun2.comp_left hfa)
        (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
          (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right DefinableFun1.succ)
            (DefinableFun2.comp_left hfb)))
    exact Definable1.ex_pair hPA
      (R := fun j a' b' => ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i))
      (Definable1.all ((Definable2.app2 Definable2.le DefinableFun2.snd
          (DefinableFun2.comp_left (pa_definableFun1_cFst hPA))).imp
        (Definable2.eq_fun2 hbeta_u_i (DefinableFun2.comp_right h_b))))
  have hall : ∀ j : A, ∃ a' b' : A,
      ∀ i : A, leA A i j → betaA A a' b' i = betaA A a b (succA A i) := by
    refine pa_induction hPA hP ?_ ?_
    · rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (betaA A a b (ofNatA A 1)) with ⟨a',
        b', _, h0⟩
      refine ⟨a', b', fun i hi => ?_⟩
      rw [pa_le_antisymm hPA hi (pa_zero_le hPA i), h0]; rfl
    · rintro j ⟨a', b', ha'⟩
      rcases pa_beta_extend hPA a' b' (succA A j) (betaA A a b (succA A (succA A j))) with
        ⟨a'', b'', hagree, hs⟩
      refine ⟨a'', b'', fun i hi => ?_⟩
      rcases (pa_le_succ_iff_le_or_eq hPA).mp hi with hij | rfl
      · have hilt : ltA A i (succA A j) := (pa_lt_succ_iff_le hPA).mpr hij
        rw [hagree i hilt, ha' i hij]
      · exact hs
  rcases hall k' with ⟨a', b', ha'⟩
  refine ⟨k',a',b',?_,?_,?_,?_⟩
  · rw [pa_ofNat_succ,pa_ofNat_zero,pa_succ_add hPA,pa_zero_add hPA]
  · rw [ha' _ (pa_zero_le hPA k'),hnext]
  · intro i hi
    have hsi : leA A (succA A i) k' := by
      rcases hi with ⟨d,hd⟩
      exact ⟨d,by rw [← hd,pa_succ_add hPA,← pa_add_succ hPA]⟩
    rw [ha' _ ((pa_lt_iff_le_and_ne hPA).mp hi).1,ha' _ hsi]
    refine hr.2.1 _ ?_
    rcases hi with ⟨d,hd⟩
    exact ⟨d,by rw [← hd,pa_succ_add hPA]⟩
  · rw [ha' _ (pa_le_refl hPA k'),hr.2.2]

private theorem cold_join {s t u : CStoreA A} {n : ℕ}
    (hp : ColdPath A n s t) (he : cEnumStepA A t = some u) : ColdPath A (n+1) s u := by
  have hq := cold_single hPA he
  obtain ⟨a,b,hr⟩ := hp.1
  obtain ⟨c,d,hs⟩ := hq.1
  refine ⟨?_,?_⟩
  · rw [← pa_ofNat_add hPA]
    exact arithCEnumReaches_trans hPA hr hs
  intro k aa bb v hv hk
  obtain ⟨r,c,d,heq,hr'⟩ := hp.2 hv hk
  obtain ⟨r',c',d',heq',hr''⟩ := hq.2 hr' hk
  exact ⟨r',c',d',by rw [heq,heq',← pa_add_assoc hPA,pa_ofNat_add hPA],hr''⟩

private theorem cold_path : ColdPath A 10 (cColdStoreA A) (cInitStoreA A) := by
  have h1 := cold_single hPA (coldStep0 hPA)
  have h2 := cold_join hPA h1 (coldStep1 hPA)
  have h3 := cold_join hPA h2 (coldStep2 hPA)
  have h4 := cold_join hPA h3 (coldStep3 hPA)
  have h5 := cold_join hPA h4 (coldStep4 hPA)
  have h6 := cold_join hPA h5 (coldStep5 hPA)
  have h7 := cold_join hPA h6 (coldStep6 hPA)
  have h8 := cold_join hPA h7 (coldStep7 hPA)
  have h9 := cold_join hPA h8 (coldStep8 hPA)
  exact cold_join hPA h9 (coldStep9 hPA)

theorem cColdStoreA_reaches_init :
    ∃ a b : A, ArithCEnumReaches A (ofNatA A 10) a b (cColdStoreA A) (cInitStoreA A) :=
  (cold_path hPA).1

theorem cColdStoreA_drop {k a b : A} {u : CStoreA A}
    (hr : ArithCEnumReaches A k a b (cColdStoreA A) u) (hu : cEnumStepA A u = none) :
    ∃ r c d, k = addA A (ofNatA A 10) r ∧ ArithCEnumReaches A r c d (cInitStoreA A) u :=
  (cold_path hPA).2 hr hu

theorem cColdStoreA_no_early_halt {k a b : A} {u : CStoreA A}
    (hr : ArithCEnumReaches A k a b (cColdStoreA A) u) (hu : cEnumStepA A u = none) :
    leA A (ofNatA A 10) k := by
  obtain ⟨r,_,_,h,_⟩ := cColdStoreA_drop hPA hr hu
  exact ⟨r,h.symm⟩

theorem cColdStoreA_halts_iff : ArithCColdHalts A ↔ ArithCEnumHalts A := by
  constructor
  · rintro ⟨k,a,b,u,hr,hu⟩
    obtain ⟨r,c,d,_,h⟩ := cColdStoreA_drop hPA hr hu
    exact ⟨r,c,d,u,h,hu⟩
  · rintro ⟨k,a,b,u,hr,hu⟩
    obtain ⟨c,d,h0⟩ := cColdStoreA_reaches_init hPA
    obtain ⟨c',d',h⟩ := arithCEnumReaches_trans hPA h0 hr
    exact ⟨_,c',d',u,h,hu⟩

end ZfcIndependentTm.Sigma1.J168
