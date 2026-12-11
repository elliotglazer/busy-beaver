import NPATransports
import SPATransfer
noncomputable section
namespace NightPA.Back
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cMt" => cMtA
local notation "O" => CProofA A
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

/-- Transport the common outer form of B and Y. The donor's matrix is
    exactly the negation of the translated parameter. -/
theorem outer (x a : A) {b c : A} (h : Both b c) :
    Both (cQ x (cI (cQ x b) a)) (cQ x (cI (neg a) (neg (cQ x c)))) :=
  bothQ x (chain (bothI (bothQ x h) (refl a)) (contra _ _))

theorem transB (a d : A) (had : a≠d) :
    Both (t (J168.cHBA A a d)) (cHBA A (f a) (f d)) := by
  simp only [J168.cHBA,jI,jQ,jM,tI,tQ,tM,ite_eq_right (Ne.symm had)]
  exact outer (f d) (t a) (orFlip (cM (f a) (f d)) (t a))

theorem transSub (a d h : A) (had : a≠d) (hah : a≠h) :
    t (J168.cSubQA A a d h) = cSubQA A (f a) (f h) (f d) := by
  simp only [J168.cSubQA,jQ,jI,jM,tQ,tI,tM,ite_eq_right had,ite_eq_right hah,cSubQA]

theorem transY (a d h : A) (had : a≠d) (hah : a≠h) :
    Both (t (J168.cHSA A a d h)) (cHSA A (f a) (f h) (f d)) := by
  simp only [J168.cHSA,jQ,jI,tQ,tI,transSub a d h had hah]
  exact outer (f h) (t a)
    (bothI (refl (cSubQA A (f a) (f h) (f d))) (transB a d had))

theorem transP (a d h : A) (had : a≠d) (hah : a≠h) :
    Both (t (J168.cHPA A a d h)) (cHPA A (f a) (f h) (f d)) := by
  simp only [J168.cHPA,jQ,jI,jM,tQ,tI,tM,ite_eq_right (Ne.symm had)]
  exact bothQ (f d) (bothI (transY a d h had hah) (refl (cM (f a) (f d))))

theorem toCore {p b r p' b' : A} (hp : Both p p') (hb : Both b b') (hr : Arr r cF) :
    Arr (cI p (cI b r)) (cI b' (neg p')) :=
  cProof_cComp (cProof_cSwap p b r) (mapI hb.2 (mapI hp.2 hr))

/-- A second, definable, donor recoding supplies freshness for all formulas.
    This permits no-free-variable vacuity, including when the variable
    actually occurs under its own binder. -/
def DProof (x : A) : Prop := O (SPA.Recode.f x)

theorem dRules : SPA.Rules (DProof (M:=M)) :=
  (SPA.oldFrame SPA.oldRules (SPA.codeKit M) SPA.oldSwap).pullRules SPA.Recode.tag

theorem dFresh : SPA.Fresh (DProof (M:=M)) := by
  intro a
  unfold DProof
  rw [SPA.Recode.fI,SPA.Recode.fQ]
  exact (SPA.oldFrame SPA.oldRules (SPA.codeKit M) SPA.oldSwap).vac _ _
    ((SPA.codeKit M).cleanTag SPA.Recode.tag a) (cUsesVarA_of_le le_rfl)

theorem liftO {x : A} (h : O x) : DProof x := by
  refine SPA.oldInduction _ dRules ?_ x h
  intro a d u
  simp only [DProof,cAxA5'A,SPA.Recode.fI,SPA.Recode.fQ]
  exact cProof_axA5' _ _ _

theorem stableBox (i x : A) : SPA.stable DProof (f i) (t (cQ i x)) := by
  apply SPA.vac dRules dFresh (SPA.codeKit M) _ _ (clean _ _)
  rw [tQ]
  exact ((SPA.codeKit M).nfQ _ _ _).mpr (.inl rfl)

theorem pullOne (i p r : A) (vp : SPA.stable DProof i p) :
    DProof (cI (cQ i (cI p r)) (cI p (cQ i r))) :=
  SPA.s_cComp dRules
    (dRules.mp (SPA.s_cSwap dRules _ _ _) (SPA.s_cAxA1 dRules p i r))
    (dRules.mp (SPA.s_cB dRules _ _ _) vp)

theorem pullTwo {p b : A} (i r : A) (vp : SPA.stable DProof i p) (vb : SPA.stable DProof i b) :
    DProof (cI (cQ i (cI p (cI b r))) (cI p (cI b (cQ i r)))) :=
  SPA.s_cComp dRules (pullOne i p (cI b r) vp)
    (dRules.mp (SPA.s_cB' dRules p _ _) (pullOne i b r vb))

theorem refuteCore (a d h : A) (had : a≠d) (hah : a≠h) :
    DProof (cI (t (J168.cCoreQA A a d h)) cF) := by
  have conv := toCore (transP a d h had hah) (transB a d had) (transR d h)
  have vp : SPA.stable DProof (f d) (t (J168.cHPA A a d h)) := by
    rw [J168.cHPA,jQ]
    exact stableBox d _
  have vb : SPA.stable DProof (f d) (t (J168.cHBA A a d)) := by
    rw [J168.cHBA,jQ]
    exact stableBox d _
  have pack := pullTwo (f d) (t (cE h d)) vp vb
  simp only [J168.cCoreQA,jQ,jI,jE,tQ,tI]
  rw [tQ] at conv
  exact SPA.s_cComp dRules
    (SPA.s_cRM dRules (f a) _ _ (SPA.s_cComp dRules pack (liftO conv)))
    (liftO (cProof_cHull (f a) (f h) (f d) (f_ne hah) (f_ne had)))

theorem guards {x y p z : A} (hx : O x) (hy : O y)
    (hp : Arr p cF) : Arr (cI x (cI y p)) z :=
  cProof_cComp (useThm (cI y p) hx)
    (cProof_cComp (useThm p hy) (cProof_cComp hp (cProof_cExFalso z)))

theorem transG (a d h : A) (had : a≠d) (hah : a≠h) : DProof (t (J168.cAxGA A a d h)) := by
  simp only [J168.cAxGA,jI,jM,tI,tD]
  exact SPA.s_cComp dRules (liftO (useThm _ (transA34 a d h had hah)))
    (SPA.s_cComp dRules (liftO (useThm _ (transVM a d h had hah)))
      (SPA.s_cComp dRules (refuteCore a d h had hah) (SPA.s_cExFalso dRules _)))

theorem imageRules : Rules (fun a : A => DProof (t a)) where
  defP ha := dRules.defP (defT ha)
  ax0 := by rw [t0]; exact dRules.ax0
  axA16 := fun a d h => liftO (transA16 a d h)
  axA7 := fun a d h u _ => liftO (transA7 a d h u)
  axG := transG
  mp := by
    intro a b hab ha
    rw [tI] at hab
    exact dRules.mp hab ha
  gen := by
    intro i a ha
    rw [tQ]
    exact dRules.gen (f i) ha

theorem translate {p : A} (hp : J168.CProofA A p) : DProof (t p) :=
  newInduction _ imageRules p hp

theorem originalOfNight (h : J168.CProofA A 1) : O 1 := by
  have hh := translate h
  rw [t1] at hh
  have one : DProof (1:A) :=
    dRules.mp (SPA.s_cExFalso dRules 1) (dRules.mp (SPA.s_cDomainD dRules 3) hh)
  exact SPA.collapse SPA.Recode.tag SPA.oldRules one

#print axioms dRules
#print axioms dFresh
#print axioms liftO
#print axioms stableBox
#print axioms refuteCore
#print axioms transB
#print axioms transP
#print axioms transG
#print axioms imageRules
#print axioms translate
#print axioms originalOfNight
end NightPA.Back
