import NPAPure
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

theorem negateConclusion {x y z : A} (h : Arr x (cI y z)) :
    Arr (neg z) (cI x (neg y)) :=
  cProof_mp (cProof_cSwap x (neg z) (neg y)) (cProof_cComp h (cProof_cContra y z))

theorem mergePremises {x a b d : A} (ha : Arr x a) (hb : Arr x b) (h0 : Arr d cF) :
    Arr (cI a (cI b d)) (neg x) :=
  cProof_cComp (mapI ha (pre d hb)) (cProof_cComp (cProof_cContr x d) (post x h0))

/-- A pair of negative transports in the donor's order supplies both positive
    transports, combined under a single test box. -/
theorem buildTest (p q : A) :
    Arr (cQ 1 (cI (cM 1 q) (cM 1 p)))
      (cI (cQ 1 (cI (cM q 1) (cM p 1))) (test p q)) := by
  let l := cI (cMt 1 p) (cMt 1 q)
  let r := cI (cMt p 1) (cMt q 1)
  have first : Arr (cQ 1 (cI (cM 1 q) (cM 1 p))) (cQ 1 r) :=
    cProof_cRM 1 _ _ (cProof_cContra _ _)
  have second : Arr (cQ 1 (cI (cM q 1) (cM p 1))) (cQ 1 l) :=
    cProof_cRM 1 _ _ (cProof_cContra _ _)
  have sw : Arr (cQ 1 r) (cI (cQ 1 l) (test p q)) :=
    cProof_mp (cProof_cSwap _ _ _) (boxedAnd 1 l r)
  exact cProof_cComp first (cProof_cComp sw (pre _ second))

theorem recoverE (i j : A) : Arr (t (cE i j)) (cE (f i) (f j)) := by
  rw [tE]
  exact cProof_cComp (eqTagEq i j).1 (cProof_cComp (negateConclusion (buildTest _ _))
    (cProof_cA34Q 1 (f i) (f j) (Ne.symm (f_ne1 i)) (Ne.symm (f_ne1 j))))

/-- The negative equality tag can be contradicted after binding the second label.
    This includes i=j. -/
theorem transR (d h : A) : Arr (t (cQ d (cE h d))) cF := by
  rw [tQ]
  exact cProof_cComp (cProof_cRM (f d) _ _ (recoverE h d)) (cProof_axA2 (f h) (f d))

theorem atLeft (a d h : A) (had : a≠d) (hah : a≠h) :
    Arr (test (f h) (f d)) (cI (cM (f d) (f a)) (cM (f h) (f a))) := by
  let l := cI (cMt 1 (f h)) (cMt 1 (f d))
  let r := cI (cMt (f h) 1) (cMt (f d) 1)
  have first := cProof_cRM 1 _ _ (cProof_cAnd_elimL l r)
  have inst := tA_qinst1 1 (f a) (f h) (f d) (f_ne1 h) (Ne.symm (f_ne hah))
    (f_ne1 d) (Ne.symm (f_ne had))
  exact cProof_cComp first (cProof_cComp inst (cProof_cContraN (cM (f h) (f a)) (cM (f d) (f a))))

theorem atRight (a d h : A) (had : a≠d) (hah : a≠h) :
    Arr (test (f h) (f d)) (cI (cM (f a) (f d)) (cM (f a) (f h))) := by
  let l := cI (cMt 1 (f h)) (cMt 1 (f d))
  let r := cI (cMt (f h) 1) (cMt (f d) 1)
  have second := cProof_cRM 1 _ _ (cProof_cAnd_elimR l r)
  have inst := tA_qinst2 1 (f a) (f h) (f d) (f_ne1 h) (Ne.symm (f_ne hah))
    (f_ne1 d) (Ne.symm (f_ne had))
  exact cProof_cComp second (cProof_cComp inst (cProof_cContraN (cM (f a) (f h)) (cM (f a) (f d))))

/-- The common result in Chime's conjunction encoding is the equality
    tag. Its negation implies the common test. -/
theorem samePremises {x a b z : A} (ha : Arr x a) (hb : Arr x b)
    (hz : Both z (neg x)) : Arr (cI a (cI b z)) z := by
  have nz : Arr (neg z) x :=
    cProof_cComp (cProof_mp (cProof_cContra (neg x) z) hz.2) (cProof_cDne x)
  have tt : Arr (cI a (cI b z)) (cI x z) :=
    cProof_cComp (mapI ha (pre z hb)) (cProof_cContr x z)
  exact cProof_cComp tt (cProof_cComp (pre z nz) (cProof_cPeirce z cF))

theorem transA34 (a d h : A) (had : a≠d) (hah : a≠h) : O (t (J168.cA34QA A a d h)) := by
  simp only [J168.cA34QA,jI,jM,jE,tI,tM,tE,ite_eq_right had,ite_eq_right hah,
    ite_eq_right (Ne.symm had),ite_eq_right (Ne.symm hah)]
  exact samePremises (atLeft a d h had hah) (atRight a d h had hah) (eqTagEq h d)

#print axioms transR
#print axioms transA34
end NightPA.Back
