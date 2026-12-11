import NPARec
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
open SPA.Recode
set_option linter.unusedSimpArgs false

/-- Read the tag and translated children of one translated node.
    This auxiliary discriminator is external to PA. The property to
    which strong induction applies uses only the graph of t. -/
def inspect (m : A) : Key A :=
  if m < 4 then .lit m
  else if num m = 0 then .node 0 (left m) (right m)
  else if num m = 2 then .node 2 (left (right m)) (left (left m))
  else if right m = 3 then
    if left m < 4 then .lit (if left m = cF then 1 else 3)
    else
      let u := left (left m)
      if num u = 0 then .node 2 (left (right (left u))) (left (right (left u)))
      else
        let a := left (left (left u))
        .node 3 (left (left (left (left a)))) (left (left (left (right a))))
  else .node 1 (left m) (left (right m))

theorem smallTag (a : A) (h : a < 4) : inspect (t a) = .lit a := by
  rcases split4 a h with rfl|rfl|rfl|rfl <;>
    simp [t0,t1,t2,t3,cFA_pam_eqR,inspect,lt0,lt2,pne02',pne12',pne01'.symm]

theorem inspectI (a b : A) : inspect (t (cI a b)) = .node 0 (t a) (t b) := by
  simp [tI,inspect]
theorem inspectQ (i a : A) : inspect (t (cQ i a)) = .node 1 (t a) (t i) := by
  simp only [tQ,inspect,largeQ,ite_false,numQ,ite_eq_right pne01'.symm,
    ite_eq_right pne12',rightQ,ite_eq_right (f_ne3 i),leftQ]
  simp only [f,neg,leftI]
theorem inspectM (a b : A) : inspect (t (cM a b)) = .node 2 (t a) (t b) := by
  rw [tM]
  split
  · next h => subst b; simp [diag,inspect,neg,f,pne01'.symm,pne12']
  · simp [inspect,neg,f,pne02'.symm]
theorem inspectE (a b : A) : inspect (t (cE a b)) = .node 3 (t a) (t b) := by
  simp [tE,eqTag,neg,test,cAndA,cMtA,f,inspect,pne01'.symm,pne12']

theorem bigTag (a : A) (h : 4 ≤ a) :
    inspect (t a) = .node (num a) (t (left a)) (t (right a)) := by
  rcases code_casesA h with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;>
    simp only [inspectI,inspectQ,inspectM,inspectE,leftI,leftQ,leftM,leftE,
      rightI,rightQ,rightM,rightE,numI,numQ,numM,numE]

theorem tinj : Function.Injective (t (M:=M)) := by
  have hd : PADef1 (fun x : A ↦ ∀ y : A, t x = t y → x = y) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → A ↦ t (xs 0) = t (xs 1) → xs 0 = xs 1) :=
      paDef_imp (paDef_eq (defT (paFun_proj 0)) (defT (paFun_proj 1))) (paDef_eq (paFun_proj 0) (paFun_proj 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    simp [Fin.snoc]
  intro a b
  suffices ∀ x y : A, t x = t y → x = y from this a b
  refine strong_ind1 hd ?_
  intro x ih y e
  have g := congrArg inspect e
  rcases lt_or_ge x 4 with hx|hx <;> rcases lt_or_ge y 4 with hy|hy
  · rw [smallTag _ hx,smallTag _ hy] at g; exact Key.lit.inj g
  · rw [smallTag _ hx,bigTag _ hy] at g; contradiction
  · rw [bigTag _ hx,smallTag _ hy] at g; contradiction
  · rw [bigTag _ hx,bigTag _ hy] at g
    obtain ⟨hnum,hl,hr⟩ := Key.node.inj g
    have bl : left x = left y := ih _ (fstC_sub4_ltR hx) _ hl
    have br : right x = right y := ih _ (sndC_sub4_ltR hx) _ hr
    nth_rw 1 [← rebuild hx]
    rw [bl,br,hnum,rebuild hy]

theorem finj : Function.Injective (f (M:=M)) := by
  intro a b h
  apply tinj
  have e := congrArg left h
  simpa only [f,neg,leftI] using e

theorem f_ne {a b : A} (h : a≠b) : f a ≠ f b := fun he => h (finj he)

#print axioms tinj
#print axioms finj
end NightPA.Back
