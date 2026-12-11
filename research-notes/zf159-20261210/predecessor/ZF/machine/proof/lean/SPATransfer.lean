import SPAFrame
noncomputable section
namespace SPA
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
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cCoreQ" => cCoreQA A
local notation "cHB" => cHBA A
local notation "cHS" => cHSA A
local notation "cHP" => cHPA A
local notation "cVMQ" => cVMQA A
local notation "cA34Q" => cA34QA A

variable {P : PAM M → Prop} {k : CodeKit M} {f : PAM M → PAM M}

theorem Tag.fne (g : Tag f) {a b : A} (h : a ≠ b) : f a ≠ f b := fun e => h (g.inj e)

namespace Frame
variable (F : Frame P k)
include F

theorem byKnown {a : A} (h : P a) (b : A) : P (cI (cI a b) b) :=
  F.r.mp (F.r.mp (s_cSwap F.r _ _ _) (s_cId F.r _)) h

theorem any7 (a d h u : A) : P (cAxA7A A a d h u) :=
  s_cComp F.r (s_cB F.r (cI a u) d a)
    (F.r.mp (s_cB' F.r (cI d a) _ _) (s_cComp F.r (s_cPeirce F.r a u) (s_cK F.r a h)))

theorem introG (v t c : A) (pv : P v) (pt : P t) (pc : P (neg c)) :
    P (neg (cI v (cI t c))) :=
  s_cComp F.r (s_cComp F.r (F.byKnown pv _) (F.byKnown pt _)) pc

theorem cn (a b : A) : P (cI (cI (neg a) (neg b)) (cI b a)) := by
  have h := s_cB F.r (neg a) (neg b) cF
  exact s_cComp F.r (s_cComp F.r h (F.r.mp (s_cB F.r _ _ _) (s_cDni F.r b)))
    (F.r.mp (s_cB' F.r b _ _) (s_cDne F.r a))

theorem dToE (x y : A) (hx : x ≠ 1) (hy : y ≠ 1) : P (cI (tagD x y) (cE x y)) :=
  s_cComp F.r (F.t 3 _ (k.cleanD hx hy)) (s_cA34Q F.r 1 x y hx.symm hy.symm)

theorem trA2 (g : Tag f) (x y : A) : P (f (cAxA2A A x y)) := by
  rw [cAxA2A,g.fi,g.fq,g.fe,g.f2]
  exact s_cComp F.r (s_cRM F.r _ _ _ (F.dToE _ _ (g.not13 x).1 (g.not13 y).1)) (F.r.axA2 _ _)

theorem raw1 (z x y : A) (hz : z ≠ 1) (hx : x ≠ 1) (hy : y ≠ 1)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    P (cI (cQ 1 (neg1 1 x y)) (cQ z (neg1 z x y))) := by
  have g : P (cI (cQ 1 (neg1 1 x y)) (neg1 z x y)) :=
    s_cComp F.r (s_cComp F.r (s_cRM F.r 1 _ _ (s_cB F.r (cM 1 y) (cM 1 x) cF))
      (F.inst1 z x y hz hx hy hzx hzy)) (F.cn (cM z x) (cM z y))
  have h := F.vac z _ (k.clean1 hx hy) ((cUsesVarA_cQA _ _ _).mpr
    ⟨hz,(cUsesVarA_cIA _ _ _).mpr ⟨(cUsesVarA_cMA _ _ _).mpr ⟨hz,hzy⟩,
      (cUsesVarA_cMA _ _ _).mpr ⟨hz,hzx⟩⟩⟩)
  exact s_cComp F.r h (s_cRM F.r z _ _ g)

theorem raw2 (z x y : A) (hz : z ≠ 1) (hx : x ≠ 1) (hy : y ≠ 1)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    P (cI (cQ 1 (neg2 1 x y)) (cQ z (neg2 z x y))) := by
  have g : P (cI (cQ 1 (neg2 1 x y)) (neg2 z x y)) :=
    s_cComp F.r (s_cComp F.r (s_cRM F.r 1 _ _ (s_cB F.r (cM y 1) (cM x 1) cF))
      (F.inst2 z x y hz hx hy hzx hzy)) (F.cn (cM x z) (cM y z))
  have h := F.vac z _ (k.clean2 hx hy) ((cUsesVarA_cQA _ _ _).mpr
    ⟨hz,(cUsesVarA_cIA _ _ _).mpr ⟨(cUsesVarA_cMA _ _ _).mpr ⟨hzy,hz⟩,
      (cUsesVarA_cMA _ _ _).mpr ⟨hzx,hz⟩⟩⟩)
  exact s_cComp F.r h (s_cRM F.r z _ _ g)

theorem tr34 (z x y : A) (hz : z ≠ 1) (hx : x ≠ 1) (hy : y ≠ 1)
    (hzx : z ≠ x) (hzy : z ≠ y) (hx3 : x ≠ 3) (hy3 : y ≠ 3) :
    P (cI (predicateD z x y) (tagD x y)) := by
  have h1 := F.raw1 z x y hz hx hy hzx hzy
  have h2 := F.raw2 z x y hz hx hy hzx hzy
  have g : P (cI (predicateD z x y) (predicateD 1 x y)) :=
    s_cComp F.r (F.r.mp (s_cB F.r _ _ _) h1)
      (F.r.mp (s_cB' F.r _ _ _) (F.r.mp (s_cB F.r _ _ cF) h2))
  have e : cUsesVarA 3 (predicateD 1 x y) = 0 := by
    simp only [predicateD,neg1,neg2,neg,cUsesVarA_cIA,cUsesVarA_cQA,cUsesVarA_cMA,cUsesVarA_cFA,and_true]
    exact ⟨⟨threeNeOne,⟨threeNeOne,hy3.symm⟩,threeNeOne,hx3.symm⟩,
      ⟨threeNeOne,⟨hy3.symm,threeNeOne⟩,hx3.symm,threeNeOne⟩⟩
  exact s_cComp F.r g (F.vac 3 _ (k.cleanD hx hy) e)

theorem trVm (g : Tag f) (a d h : A) (had : a ≠ d) (hah : a ≠ h) :
    P (f (cVMQ a d h)) := by
  rw [cVMQA,g.fi,g.fq]
  by_cases hdh : d=h
  · subst h
    rw [g.diag]
    exact F.r.mp (s_cK F.r _ _) (F.r.gen _ (F.r.gen 3 (s_cId F.r _)))
  · rw [g.fm _ _ hdh]
    exact s_cVM F.r _ _ _ (g.fne had) (g.fne hah)

theorem trG (g : Tag f) (a d h : A) (had : a ≠ d) (hah : a ≠ h) : P (f (cAxGA A a d h)) := by
  rw [cAxGA,g.fi,g.fi,g.fi,g.f2]
  refine F.introG _ _ _ (F.trVm g a d h had hah) ?_ ?_
  · simp only [cA34QA,g.fi,g.fq,g.f2,g.fm _ _ had,g.fm _ _ hah,g.fm _ _ had.symm,
      g.fm _ _ hah.symm,g.fe]
    exact F.tr34 _ _ _ (g.not13 a).1 (g.not13 d).1 (g.not13 h).1 (g.fne had) (g.fne hah)
      (g.not13 d).2 (g.not13 h).2
  · simp only [cCoreQA,cHBA,cHPA,cHSA,cSubQA,g.fi,g.fq,g.f2,g.fm _ _ hah,
      g.fm _ _ had.symm,g.fm _ _ hah.symm]
    exact s_cHull F.r _ _ _ (g.fne had) (g.fne hah)

theorem pullRules (g : Tag f) : Rules (fun a => P (f a)) where
  defP := fun h => F.r.defP (g.defF h)
  ax0 := by rw [g.f0]; exact F.r.ax0
  axA16 := by
    intro a d h
    simp only [cAxA16A,g.fi,g.fq,g.f2]
    exact F.r.axA16 _ _ _
  axA2 := F.trA2 g
  axA7 := by
    intro a d h u _
    simp only [cAxA7A,g.fi]
    exact F.any7 _ _ _ _
  axG := F.trG g
  mp := by
    intro a b i j
    rw [g.fi] at i
    exact F.r.mp i j
  gen := by
    intro d a h
    rw [g.fq]
    exact F.r.gen _ h

end Frame

variable {O S : PAM M → Prop}

theorem fromOld (k : CodeKit M) (g : Tag f) (o : Induction O SwapQ)
    (r : Rules S) (s : Fresh S) : ∀ a, O a → S (f a) := by
  refine o (fun a => S (f a)) ((freshFrame r k s).pullRules g) ?_
  intro a d h
  simp only [cAxA5'A,g.fi,g.fq]
  exact swap r s k (f a) (f d) (f h) (k.cleanTag g h)

theorem toOld (k : CodeKit M) (g : Tag f) (r : Rules O) (o : SwapQ O)
    (s : Induction S Fresh) : ∀ a, S a → O (f a) := by
  refine s (fun a => O (f a)) ((oldFrame r k o).pullRules g) ?_
  intro a
  rw [g.fi,g.fq]
  exact (oldFrame r k o).vac (f a) _ (k.cleanTag g a) (cUsesVarA_of_le le_rfl)

theorem collapse (g : Tag f) (r : Rules P) (h : P (f 1)) : P 1 := by
  rw [g.f1] at h
  exact r.mp (s_cExFalso r _) (r.mp (s_cDomainD r 3) h)

theorem converted (k : CodeKit M) (g : Tag f) (ro : Rules O) (o : SwapQ O)
    (oi : Induction O SwapQ) (rs : Rules S) (s : Fresh S) (si : Induction S Fresh) :
    S 1 ↔ O 1 :=
  ⟨fun h => collapse g ro (toOld k g ro o si 1 h),
   fun h => collapse g rs (fromOld k g oi rs s 1 h)⟩

theorem equivalent (k : CodeKit M) (g : Tag f) (rs : Rules S) (s : Fresh S)
    (si : Induction S Fresh) : S 1 ↔ CProofA A 1 :=
  converted k g oldRules oldSwap oldInduction rs s si

#print axioms Frame.trG
#print axioms fromOld
#print axioms toOld
#print axioms equivalent
end SPA
