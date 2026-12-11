import SPAInterface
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

theorem oldRules : Rules (CProofA A) where
  defP := paDef_cProofA
  ax0 := cProof_zero
  axA16 := cProof_axA16
  axA2 := cProof_axA2
  axA7 := cProof_axA7
  axG := cProof_axG
  mp := cProof_mp
  gen := cProof_gen

theorem oldSwap : SwapQ (CProofA A) := cProof_axA5'

theorem oldInduction : Induction (CProofA A) SwapQ := by
  intro Q r s φ h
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
  have step : IsCProofStepA A a b i := hsteps i ((leA_pam_iff _ _).mpr hi)
  have prev : ∀ j, ltA A j i → Q (betaA A a b j) := by
    intro j hj
    have hj' := (ltA_pam_iff _ _).mp hj
    exact ih j hj' (le_trans (le_of_lt hj') hi)
  rcases step with hz | ⟨u,v,w,_,_,_,e⟩ | ⟨v,w,_,_,e⟩ | ⟨u,v,w,_,_,_,e⟩ |
    ⟨u,v,w,t,_,_,_,ht,e⟩ | ⟨u,v,w,_,_,_,hv,hw,e⟩ | ⟨j,k,hj,hk,e⟩ | ⟨j,d,hj,_,e⟩
  · rw [hz, zeroA_pam]; exact r.ax0
  · rw [e]; exact r.axA16 _ _ _
  · rw [e]; exact r.axA2 _ _
  · rw [e]; exact s _ _ _
  · rw [e]; exact r.axA7 _ _ _ _ ((leA_pam_iff _ _).mp ht)
  · rw [e]; exact r.axG _ _ _ hv hw
  · have g := prev j hj
    rw [e] at g
    exact r.mp g (prev k hk)
  · rw [e]; exact r.gen d (prev j hj)

#print axioms oldInduction
end SPA
