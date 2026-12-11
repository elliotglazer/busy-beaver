/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Internal proof of injectivity using an external one-layer discriminator.
Small numerals case split adapted from the pinned Git donor's InternalCGB2HilbertBase.
Copyright (c) 2026 Google LLC. All rights reserved. Apache 2.0 per donor LICENSE.
-/
import FRec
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
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false
theorem split4 (c : A) (hlt : c < 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · have h1le : (1 : PAM M) ≤ c := by
      have hpos : 0 < c := lt_of_le_of_ne (zero_le_pam _) (Ne.symm h0)
      rcases hpos with ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; ring⟩
    by_cases h1 : c = 1
    · exact Or.inr (Or.inl h1)
    · have h2le : (2 : PAM M) ≤ c := by
        have hlt1 : (1 : PAM M) < c := lt_of_le_of_ne h1le (Ne.symm h1)
        rcases hlt1 with ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; ring⟩
      by_cases h2 : c = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · have h3le : (3 : PAM M) ≤ c := by
          have hlt2 : (2 : PAM M) < c := lt_of_le_of_ne h2le (Ne.symm h2)
          rcases hlt2 with ⟨k, hk⟩
          exact ⟨k, by rw [← hk]; ring⟩
        have hlt3 : c < (3 : PAM M) + 1 := by
          simpa [show (3 : PAM M) + 1 = 4 by ring] using hlt
        exact Or.inr (Or.inr (Or.inr (le_antisymm (lt_add_one_iff_le.mp hlt3) h3le)))


def left (n : A) := fstC A ((n-4)/4)
def right (n : A) := sndC A ((n-4)/4)
def num (n : A) := (n-4)%4

@[simp] theorem leftI (a b : A) : left (iC a b) = a := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cI a b
  rw [left,hq,rc_fstC_pairC]
@[simp] theorem rightI (a b : A) : right (iC a b) = b := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cI a b
  rw [right,hq,rc_sndC_pairC]
@[simp] theorem numI (a b : A) : num (iC a b) = 0 := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cI a b
  exact hr
@[simp] theorem largeI (a b : A) : ¬ iC a b < 4 := not_lt_of_ge (rc_dec_cI a b).1
@[simp] theorem leftQ (a b : A) : left (qC a b) = b := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cQ a b
  rw [left,hq,rc_fstC_pairC]
@[simp] theorem rightQ (a b : A) : right (qC a b) = a := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cQ a b
  rw [right,hq,rc_sndC_pairC]
@[simp] theorem numQ (a b : A) : num (qC a b) = 1 := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cQ a b
  exact hr
@[simp] theorem largeQ (a b : A) : ¬ qC a b < 4 := not_lt_of_ge (rc_dec_cQ a b).1
@[simp] theorem leftM (a b : A) : left (mC a b) = a := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cM a b
  rw [left,hq,rc_fstC_pairC]
@[simp] theorem rightM (a b : A) : right (mC a b) = b := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cM a b
  rw [right,hq,rc_sndC_pairC]
@[simp] theorem numM (a b : A) : num (mC a b) = 2 := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cM a b
  exact hr
@[simp] theorem largeM (a b : A) : ¬ mC a b < 4 := not_lt_of_ge (rc_dec_cM a b).1
@[simp] theorem leftE (a b : A) : left (eC a b) = a := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cE a b
  rw [left,hq,rc_fstC_pairC]
@[simp] theorem rightE (a b : A) : right (eC a b) = b := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cE a b
  rw [right,hq,rc_sndC_pairC]
@[simp] theorem numE (a b : A) : num (eC a b) = 3 := by
  obtain ⟨hc,hq,hr⟩ := rc_dec_cE a b
  exact hr
@[simp] theorem largeE (a b : A) : ¬ eC a b < 4 := not_lt_of_ge (rc_dec_cE a b).1

theorem lt0 : (0 : A) < 4 := by simpa using rc_lt4 (M:=M) 0 (by decide)
theorem lt1 : (1 : A) < 4 := by simpa using rc_lt4 (M:=M) 1 (by decide)
theorem lt2 : (2 : A) < 4 := by simpa using rc_lt4 (M:=M) 2 (by decide)
theorem lt3 : (3 : A) < 4 := by simpa using rc_lt4 (M:=M) 3 (by decide)

theorem away {a : A} (h : ¬a < 4) : a ≠ 1 ∧ a ≠ 3 :=
  ⟨fun e => h (e.symm ▸ lt1), fun e => h (e.symm ▸ lt3)⟩

theorem not13 (a : A) : f a ≠ 1 ∧ f a ≠ 3 := by
  by_cases h : a < 4
  · rcases split4 a h with rfl|rfl|rfl|rfl
    · rw [f0]; exact ⟨pne01',pne03'⟩
    · rw [f1]; exact away (largeQ _ _)
    · rw [f2]; exact ⟨pne12'.symm,pne23'⟩
    · rw [f3]; exact away (largeQ _ _)
  · rcases code_casesA (le_of_not_gt h) with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
    · rw [e,fI]; exact away (largeI _ _)
    · rw [e,fQ]; exact away (largeQ _ _)
    · rw [e,fM]; split
      · exact away (largeQ _ _)
      · exact away (largeM _ _)
    · rw [e,fE]; exact away (largeQ _ _)

inductive Key (U : Type) where
  | lit (u : U)
  | node (t x y : U)

def unwrap (x : A) : Key A :=
  if x < 4 then .lit (if x = 0 then 3 else 1)
  else if num (left x) = 2 then .node 2 (right (left x)) (right (left x))
  else .node 3 (right (right (left (left x)))) (right (left (left (left x))))

def view (x : A) : Key A :=
  if x < 4 then .lit x
  else if num x = 1 ∧ right x = 3 then unwrap (left x)
  else .node (num x) (left x) (right x)

theorem vsmall (a : A) (h : a < 4) : view (f a) = .lit a := by
  rcases split4 a h with rfl|rfl|rfl|rfl <;>
    simp [f0,f1,f2,f3,cFA_pam_eqR,view,unwrap,lt0,lt2,pne02'.symm]

theorem vI (a b : A) : view (f (iC a b)) = .node 0 (f a) (f b) := by
  simp [fI,view,pne01']
theorem vQ (a b : A) : view (f (qC a b)) = .node 1 (f b) (f a) := by
  simp [fQ,view,(not13 a).2]
theorem vM (a b : A) : view (f (mC a b)) = .node 2 (f a) (f b) := by
  rw [fM]
  split
  · next h => subst b; simp [mTag,view,unwrap]
  · simp [view,pne12'.symm]
theorem vE (a b : A) : view (f (eC a b)) = .node 3 (f a) (f b) := by
  simp [fE,dTag,view,unwrap,pne12']

theorem vbig (a : A) (h : 4 ≤ a) :
    view (f a) = .node (num a) (f (left a)) (f (right a)) := by
  rcases code_casesA h with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> simp only [vI,vQ,vM,vE,leftI,
    leftQ,leftM,leftE,rightI,rightQ,rightM,rightE,numI,numQ,numM,numE]

theorem rebuild {u : A} (h : 4 ≤ u) :
    4 * pairC A (left u) (right u) + num u + 4 = u := by
  rw [left,right,num,pa_pairC_unpairC pam_models_PA,div_add_mod_pam,add_comm,add_sub_of_le_pam h]

theorem inj : Function.Injective (f (M:=M)) := by
  have hd : PADef1 (fun x : A ↦ ∀ y : A, f x = f y → x = y) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → A ↦ f (xs 0) = f (xs 1) → xs 0 = xs 1) :=
      paDef_imp (paDef_eq (ff (paFun_proj 0)) (ff (paFun_proj 1))) (paDef_eq (paFun_proj 0) (paFun_proj 1))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    simp [Fin.snoc]
  intro a b
  suffices ∀ x y : A, f x = f y → x = y from this a b
  refine strong_ind1 hd ?_
  intro x ih y e
  have g := congrArg view e
  rcases lt_or_ge x 4 with hx|hx <;> rcases lt_or_ge y 4 with hy|hy
  · rw [vsmall _ hx,vsmall _ hy] at g; exact Key.lit.inj g
  · rw [vsmall _ hx,vbig _ hy] at g; contradiction
  · rw [vbig _ hx,vsmall _ hy] at g; contradiction
  · rw [vbig _ hx,vbig _ hy] at g
    obtain ⟨hnum,hl,hr⟩ := Key.node.inj g
    have bl : left x = left y := ih _ (fstC_sub4_ltR hx) _ hl
    have br : right x = right y := ih _ (sndC_sub4_ltR hx) _ hr
    nth_rw 1 [← rebuild hx]
    rw [bl,br,hnum,rebuild hy]

theorem tag : Tag (f (M:=M)) where
  defF := ff
  inj := inj
  not13 := not13
  f0 := f0
  f1 := f1
  f2 := by rw [cFA_pam_eqR,f2]
  f3 := f3
  fi := fI
  fq := fQ
  fm := fun a b h => by rw [fM,ite_eq_right h]
  diag := fun a => by rw [fM,ite_eq_left rfl]; rfl
  fe := fE
#print axioms tag
end SPA.Recode
