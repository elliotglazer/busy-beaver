import MTester
import SPAOld
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "I" => cIA A
local notation "Q" => cQA A
local notation "E" => cEA A
local notation "L" => cMA A
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1500000
open OpenNight
local notation "F" => cFA A
set_option maxRecDepth 4096
variable (s : Fields P)
include r

theorem bOld {a h : A} (ah : a ≠ h) (w : World P) :
    V (cHBA A a h) w ↔ B (idx h) (idx a) (V a) w := by
  simp only [cHBA,vi r,vq r,vn ah,vf r,B]
  constructor
  · intro z t e u
    apply Classical.byContradiction
    intro k
    exact z t e u (fun v l g m => k ⟨v,l,g,m⟩)
  · intro z t e u b
    obtain ⟨v,l,g,m⟩ := z t e u
    exact b v l g m

theorem uOld {a d h : A} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cSubQA A a d h) w ↔ U (idx h) (idx d) (idx a) w := by
  simp only [cSubQA,vi r,vq r,vn (Ne.symm ad),vn (Ne.symm ah),U]
  exact ⟨fun z v e g => Classical.byContradiction (fun n => z v e n g),fun z v e n g => n (z v e g)⟩

theorem pOld {a d h : A} (ad : a ≠ d) (ah : a ≠ h) (w : World P) :
    V (cHPA A a d h) w ↔ H (idx h) (idx d) (idx a) (V a) w := by
  simp only [cHPA,cHSA,vi r,vq r,vn ah,vf r,bOld r ah,uOld r ad ah,H]
  constructor
  · intro z t e u
    apply Classical.byContradiction
    intro k
    exact z t e (fun v l g b => k ⟨v,l,g,b⟩) u
  · intro z t e b u
    obtain ⟨v,l,g,m⟩ := z t e u
    exact b v l g m

include s

theorem oldG {a d h : A} (ad : a ≠ d) (ah : a ≠ h) {w : World P}
    (mw : Mark w) : V (cAxGA A a d h) w := by
  simp only [cAxGA,vi r,vf r]
  intro z
  have e := z (oldVM r ad ah w) (oldA34 r s ad ah w)
  simp only [cCoreQA,vq r,vi r,vf r,bOld r ah,pOld r ad ah] at e
  obtain ⟨v,t,b,u⟩ := s.restore a d h w ad ah mw
  exact e v t b u


theorem oldSwap : SPA.SwapQ (Pr marker P) := by
  intro a d h
  apply (prMark r _).mpr
  intro w _
  simp only [cAxA5'A,vi r]
  unfold V
  simp only [trQ,valQ]
  exact s.commute _ _ _ w (goodIdx d) (goodIdx a)

theorem oldRules : SPA.Rules (Pr marker P) where
  defP := defPr r marker
  ax0 := (prMark r _).mpr (fun w _ => v0 r w)
  axA16 := fun a d h => (prMark r _).mpr (fun w _ => old16 r a d h w)
  axA2 := fun d h => (prMark r _).mpr (fun w _ => oldA2 r s d h w)
  axA7 := fun a d h u _ => (prMark r _).mpr (fun w _ => old7 r a d h u w)
  axG := fun a d h ad ah => (prMark r _).mpr (fun _ m => oldG r s ad ah m)
  mp := by
    intro a b hab ha
    apply (prMark r _).mpr
    intro w m
    exact (vi r _ _ w).mp ((prMark r _).mp hab w m) ((prMark r _).mp ha w m)
  gen := by
    intro i a ha
    apply (prMark r _).mpr
    intro w m
    exact (vq r _ _ w).mpr fun v t => (prMark r _).mp ha v (keepMark r i t m)

/-- The induction ranges over the beta-coded proof inside the model. The
    semantic interpretation is used to show closure of the definable predicate
    Pr marker P. Worlds themselves are never quantified over by PA induction. -/
theorem translated {a : A} (ha : CProofA A a) : Pr marker P a :=
  SPA.oldInduction _ (oldRules r s) (oldSwap r s) a ha

theorem fromOld (h : CProofA A 1) : P 1 := by
  apply valid r
  intro w
  obtain ⟨v,m⟩ := s.start w
  exact False.elim ((v1 r v).mp ((prMark r _).mp (translated r s h) v m))

#print axioms bOld
#print axioms pOld
#print axioms oldG
#print axioms oldRules
#print axioms oldSwap
#print axioms translated
#print axioms fromOld
end Mid
