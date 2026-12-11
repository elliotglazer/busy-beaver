/- Four definable operations on arbitrary raw codes in PA, including nonstandard inputs. -/
import SPAFold
import SPAInterface

noncomputable section
namespace SPA
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open Fold

variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A

namespace Fold

/-- Dispatch on the remainder after subtracting 4 and dividing by 4. -/
def pick (tag i q m e : A) : A :=
  if tag = 0 then i else if tag = 1 then q else if tag = 2 then m else e

theorem defPick {k} {t i q m e : (Fin k → A) → A}
    (ht : PAFunN k t) (hi : PAFunN k i) (hq : PAFunN k q) (hm : PAFunN k m) (he : PAFunN k e) :
    PAFunN k (fun xs => pick (t xs) (i xs) (q xs) (m xs) (e xs)) :=
  paFun_ite (paDef_eq ht (paFun_const 0)) hi
    (paFun_ite (paDef_eq ht (paFun_const 1)) hq
      (paFun_ite (paDef_eq ht (paFun_const 2)) hm he))

theorem pick0 (i q m e : A) : pick 0 i q m e = i := by simp only [pick, ite_true]
theorem pick1 (i q m e : A) : pick 1 i q m e = q := by
  simp only [pick, ite_eq_right one_ne_zero_pam, ite_true]
theorem pick2 (i q m e : A) : pick 2 i q m e = m := by
  have h20 : (2 : A) ≠ 0 := by
    simpa using (mt natCast_inj_pam.mp (by decide : (2 : ℕ) ≠ 0) :
      ((2 : ℕ) : A) ≠ ((0 : ℕ) : A))
  have h21 : (2 : A) ≠ 1 := by
    simpa using (mt natCast_inj_pam.mp (by decide : (2 : ℕ) ≠ 1) :
      ((2 : ℕ) : A) ≠ ((1 : ℕ) : A))
  simp only [pick, ite_eq_right h20, ite_eq_right h21, ite_true]
theorem pick3 (i q m e : A) : pick 3 i q m e = e := by
  have h30 : (3 : A) ≠ 0 := by
    simpa using (mt natCast_inj_pam.mp (by decide : (3 : ℕ) ≠ 0) :
      ((3 : ℕ) : A) ≠ ((0 : ℕ) : A))
  have h31 : (3 : A) ≠ 1 := by
    simpa using (mt natCast_inj_pam.mp (by decide : (3 : ℕ) ≠ 1) :
      ((3 : ℕ) : A) ≠ ((1 : ℕ) : A))
  have h32 : (3 : A) ≠ 2 := by
    simpa using (mt natCast_inj_pam.mp (by decide : (3 : ℕ) ≠ 2) :
      ((3 : ℕ) : A) ≠ ((2 : ℕ) : A))
  simp only [pick, ite_eq_right h30, ite_eq_right h31, ite_eq_right h32]

def bit (P : Prop) [Decidable P] : A := if P then 1 else 0

theorem bitOne {P : Prop} [Decidable P] : bit (M := M) P = 1 ↔ P := by
  by_cases h : P
  · rw [bit, ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [bit, ite_eq_right h]
    exact ⟨fun e => absurd e.symm one_ne_zero_pam, fun hp => absurd hp h⟩

omit [PAModel M] in
theorem defBit {k} {P : (Fin k → A) → Prop} [DecidablePred P] (hp : PADefN k P) :
    PAFunN k (fun xs => bit (M := M) (P xs)) :=
  paFun_ite hp (paFun_const 1) (paFun_const 0)

def cleanRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ a := bit (a = 0 ∨ a = cFA (PAM M))
  node _ tag l r u v := pick tag (bit (u = 1 ∧ v = 1)) u (bit (l ≠ r)) 0
  dbase _ ha := defBit (paDef_or (paDef_eq ha (paFun_const 0)) (paDef_eq ha (paFun_const _)))
  dnode _ ht hl hr hu hv := defPick ht
    (defBit (paDef_and (paDef_eq hu (paFun_const 1)) (paDef_eq hv (paFun_const 1))))
    hu (defBit (paDef_not (paDef_eq hl hr))) (paFun_const 0)

def nfRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ _ := 1
  node p tag l r u v :=
    pick tag (bit (u = 1 ∧ v = 1)) (bit (p = r ∨ u = 1))
      (bit (p ≠ l ∧ p ≠ r)) (bit (p ≠ l ∧ p ≠ r))
  dbase _ _ := paFun_const 1
  dnode hp ht hl hr hu hv := defPick ht
    (defBit (paDef_and (paDef_eq hu (paFun_const 1)) (paDef_eq hv (paFun_const 1))))
    (defBit (paDef_or (paDef_eq hp hr) (paDef_eq hu (paFun_const 1))))
    (defBit (paDef_and (paDef_not (paDef_eq hp hl)) (paDef_not (paDef_eq hp hr))))
    (defBit (paDef_and (paDef_not (paDef_eq hp hl)) (paDef_not (paDef_eq hp hr))))

def depthRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ _ := 0
  node _ tag _ _ u v := pick tag (u + v + 1) (u + 1) 0 0
  dbase _ _ := paFun_const 0
  dnode _ ht _ _ hu hv := defPick ht (paFun_add (paFun_add hu hv) (paFun_const 1))
    (paFun_add hu (paFun_const 1)) (paFun_const 0) (paFun_const 0)

def renRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ a := a
  node p tag l r u v :=
    let x := (mUnpair p).1
    let t := (mUnpair p).2
    let l' := if l = x then t else l
    let r' := if r = x then t else r
    pick tag (cIA (PAM M) u v)
      (if r = x then cQA (PAM M) r l else cQA (PAM M) r u)
      (cMA (PAM M) l' r') (cEA (PAM M) l' r')
  dbase _ ha := ha
  dnode hp ht hl hr hu hv := by
    have hx := paFun_mUnpair_fst hp
    have hy := paFun_mUnpair_snd hp
    have hl' := paFun_ite (paDef_eq hl hx) hy hl
    have hr' := paFun_ite (paDef_eq hr hx) hy hr
    exact defPick ht (paFun_cIA hu hv)
      (paFun_ite (paDef_eq hr hx) (paFun_cQA hr hl) (paFun_cQA hr hu))
      (paFun_cMA hl' hr') (paFun_cEA hl' hr')

end Fold

/-- Concrete implementation of the four functions used by the PA transfer. -/
def codeKit (M : Type) [PAStructure M] [PAModel M] : CodeKit M where
  clean a := (cleanRecipe M).eval 0 a = 1
  nf v a := (nfRecipe M).eval v a = 1
  depth a := (depthRecipe M).eval 0 a
  ren x t a := (renRecipe M).eval (mPair x t) a
  defClean ha := paDef_eq ((cleanRecipe M).defEval (paFun_const 0) ha) (paFun_const 1)
  defNf hv ha := paDef_eq ((nfRecipe M).defEval hv ha) (paFun_const 1)
  defDepth ha := (depthRecipe M).defEval (paFun_const 0) ha
  defRen hx ht ha := (renRecipe M).defEval (paFun_mPair hx ht) ha
  cleanSmall {a} ha := by rw [Recipe.small _ _ ha]; exact bitOne
  cleanI a b := by rw [Recipe.imp]; simp only [cleanRecipe, pick0, bitOne]
  cleanQ x a := by rw [Recipe.box]; simp only [cleanRecipe, pick1]
  cleanM a b := by rw [Recipe.mem]; simp only [cleanRecipe, pick2, bitOne]
  cleanE a b := by
    rw [Recipe.eqn]
    simp only [cleanRecipe, pick3]
    exact Ne.symm one_ne_zero_pam
  nfSmall v {a} ha := by rw [Recipe.small _ _ ha]; rfl
  nfI v a b := by rw [Recipe.imp]; simp only [nfRecipe, pick0, bitOne]
  nfQ v x a := by rw [Recipe.box]; simp only [nfRecipe, pick1, bitOne]
  nfM v a b := by rw [Recipe.mem]; simp only [nfRecipe, pick2, bitOne]
  depthI a b := by rw [Recipe.imp]; simp only [depthRecipe, pick0]
  depthQ x a := by rw [Recipe.box]; simp only [depthRecipe, pick1]
  depthM a b := by rw [Recipe.mem]; simp only [depthRecipe, pick2]
  renSmall x t {a} ha := by rw [Recipe.small _ _ ha]; rfl
  renI x t a b := by rw [Recipe.imp]; simp only [renRecipe, pick0]
  renQ x t z a := by rw [Recipe.box]; simp only [renRecipe, pick1, mUnpair_mPair]
  renM x t a b := by rw [Recipe.mem]; simp only [renRecipe, pick2, mUnpair_mPair]

end SPA

#print axioms SPA.codeKit
