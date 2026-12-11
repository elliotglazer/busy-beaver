import SPACodeKit
import FRec

/-!
Definable syntax for the Night translation on the donor's unswapped
codes. Replacing the small false token leaves indices untouched, even
when the same numeral occurs in a label.
-/
noncomputable section
namespace OpenNight
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
open SPA.Fold

variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cM" => cMA A
local notation "cE" => cEA A
local notation "cF" => cFA A

def Good (i : A) : Prop := ∃ d : A, i = cI (cQ d 0) (cQ d 0)

theorem defGood {k : ℕ} {i : (Fin k → A) → A} (hi : PAFunN k i) :
    PADefN k (fun xs => Good (i xs)) := by
  have q := paFun_cQA (paFun_proj (M := M) (Fin.last k)) (paFun_const 0)
  have h := paDef_ex (paDef_eq (paFun_weaken hi) (paFun_cIA q q))
  exact paDefN_congr (fun xs => by simp only [Good,Fin.init_snoc,Fin.snoc_last]) h

private def valRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ a := if a = cFA (PAM M) then cMA (PAM M) 0 0 else a
  node _ tag l r u v :=
    pick tag (cIA (PAM M) u v) (cQA (PAM M) r u) (cMA (PAM M) l r) (cEA (PAM M) l r)
  dbase _ ha := paFun_ite (paDef_eq ha (paFun_cFA _)) (paFun_const _) ha
  dnode _ ht hl hr hu hv := defPick ht (paFun_cIA hu hv) (paFun_cQA hr hu)
    (paFun_cMA hl hr) (paFun_cEA hl hr)

/-- Replace exactly the formula token 2 by the raw diagonal M(0,0). -/
def val (a : A) : A := (valRecipe M).eval 0 a

theorem defVal {k : ℕ} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => val (a xs)) :=
  (valRecipe M).defEval (paFun_const 0) ha

theorem valSmall {a : A} (ha : a < 4) :
    val a = if a = cF then cM 0 0 else a := by
  rw [val,Recipe.small _ _ ha]
  rfl

theorem val0 : val (0 : A) = 0 := by
  rw [valSmall (by simpa using SPA.Recode.rc_lt4 (M := M) 0 (by decide)),cFA_pam_eqR]
  exact ite_eq_right SPA.Recode.pne02'

theorem valF : val cF = cM 0 0 := by
  have h : cF < 4 := by
    rw [cFA_pam_eqR]
    simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide)
  rw [valSmall h,ite_eq_left rfl]

theorem valI (a b : A) : val (cI a b) = cI (val a) (val b) := by
  simp only [val,Recipe.imp,valRecipe,pick0]

theorem valQ (x a : A) : val (cQ x a) = cQ x (val a) := by
  simp only [val,Recipe.box,valRecipe,pick1]

theorem valM (a b : A) : val (cM a b) = cM a b := by
  simp only [val,Recipe.mem,valRecipe,pick2]

theorem valE (a b : A) : val (cE a b) = cE a b := by
  simp only [val,Recipe.eqn,valRecipe,pick3]

open Classical in
private def safeRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ _ := 1
  node _ tag _ r u v := pick tag (bit (u = 1 ∧ v = 1)) (bit (Good r ∧ u = 1)) 1 1
  dbase _ _ := paFun_const 1
  dnode _ ht _ hr hu hv := defPick ht
    (defBit (paDef_and (paDef_eq hu (paFun_const 1)) (paDef_eq hv (paFun_const 1))))
    (defBit (paDef_and (defGood hr) (paDef_eq hu (paFun_const 1)))) (paFun_const 1) (paFun_const 1)

/-- Every binder bears a label of the form (Q_d 0 → Q_d 0). -/
def Safe (a : A) : Prop := (safeRecipe M).eval 0 a = 1

theorem defSafe {k : ℕ} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PADefN k (fun xs => Safe (a xs)) :=
  paDef_eq ((safeRecipe M).defEval (paFun_const 0) ha) (paFun_const 1)

theorem safeSmall {a : A} (ha : a < 4) : Safe a := by
  rw [Safe,Recipe.small _ _ ha]
  rfl

theorem safeI (a b : A) : Safe (cI a b) ↔ Safe a ∧ Safe b := by
  simp only [Safe,Recipe.imp,safeRecipe,pick0,bitOne]

theorem safeQ (x a : A) : Safe (cQ x a) ↔ Good x ∧ Safe a := by
  simp only [Safe,Recipe.box,safeRecipe,pick1,bitOne]

theorem safeM (a b : A) : Safe (cM a b) := by
  simp only [Safe,Recipe.mem,safeRecipe,pick2]

theorem safeE (a b : A) : Safe (cE a b) := by
  simp only [Safe,Recipe.eqn,safeRecipe,pick3]

theorem safeRenIff (k : SPA.CodeKit M) (x t a : A) (hc : k.clean a) :
    Safe (k.ren x t a) ↔ Safe a := by
  have pc := paFun_proj (M := M) (0 : Fin 1)
  have d : PADef1 (fun c : A => k.clean c → (Safe (k.ren x t c) ↔ Safe c)) :=
    paDef_imp (k.defClean pc)
      (paDef_iff (defSafe (k.defRen (paFun_const x) (paFun_const t) pc)) (defSafe pc))
  refine codeA_induction d ?_ ?_ ?_ ?_ ?_ a hc
  · intro c h _
    rw [k.renSmall x t h]
  · intro b c ib ic h
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    rw [k.renI,safeI,safeI,ib hb,ic hc]
  · intro z c ic h
    rw [k.renQ]
    split
    · exact Iff.rfl
    · rw [safeQ,safeQ,ic ((k.cleanQ z c).mp h)]
  · intro i j _
    rw [k.renM]
    exact iff_of_true (safeM _ _) (safeM _ _)
  · intro i j h
    exact (k.cleanE i j h).elim

theorem safeRen (k : SPA.CodeKit M) (x t a : A) (hc : k.clean a) (hs : Safe a) :
    Safe (k.ren x t a) :=
  (safeRenIff k x t a hc).mpr hs

#print axioms defVal
#print axioms defGood
#print axioms defSafe
#print axioms safeRenIff
#print axioms safeRen
end OpenNight
