import NPARules
import SPACodeKit
import FView
import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertTmpl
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
open SPA.Fold SPA.Recode

def neg (a : A) := cI a cF
def diag (p : A) := cQ 3 (neg (cI (cM 1 p) (cM 1 p)))
def test (p q : A) :=
  cQ 1 (cAnd (cI (cMt 1 p) (cMt 1 q)) (cI (cMt p 1) (cMt q 1)))
def eqTag (p q : A) := cQ 3 (neg (test p q))

theorem defNeg {k} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => neg (a xs)) := paFun_cIA ha (paFun_cFA k)

theorem defDiag {k} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => diag (a xs)) :=
  paFun_cQA (paFun_const 3) (defNeg (paFun_cIA (paFun_cMA (paFun_const 1) ha)
    (paFun_cMA (paFun_const 1) ha)))

theorem defEqTag {k} {a b : (Fin k → A) → A} (ha : PAFunN k a) (hb : PAFunN k b) :
    PAFunN k (fun xs => eqTag (a xs) (b xs)) :=
  paFun_cQA (paFun_const 3) (defNeg (paFun_cQA (paFun_const 1) (paFun_cAndA
    (paFun_cIA (paFun_cMtA (paFun_const 1) ha) (paFun_cMtA (paFun_const 1) hb))
    (paFun_cIA (paFun_cMtA ha (paFun_const 1)) (paFun_cMtA hb (paFun_const 1))))))

def scheme (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ a := pick a 0 (cQA (PAM M) 3 (cFA (PAM M))) (cFA (PAM M)) (cQA (PAM M) 3 0)
  node _ tag l r u v :=
    pick tag (cIA (PAM M) u v) (cQA (PAM M) (neg v) u)
      (if l=r then diag (neg u) else cMA (PAM M) (neg v) (neg u)) (eqTag (neg u) (neg v))
  dbase _ ha := defPick ha (paFun_const 0) (paFun_const _) (paFun_const _) (paFun_const _)
  dnode _ ht hl hr hu hv := defPick ht (paFun_cIA hu hv) (paFun_cQA (defNeg hv) hu)
    (paFun_ite (paDef_eq hl hr) (defDiag (defNeg hu)) (paFun_cMA (defNeg hv) (defNeg hu)))
    (defEqTag (defNeg hu) (defNeg hv))

def t (a : A) := (scheme M).eval 0 a
def f (a : A) := neg (t a)

theorem defT {k} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => t (a xs)) :=
  (scheme M).defEval (paFun_const 0) ha

theorem defF {k} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => f (a xs)) := defNeg (defT ha)

theorem t0 : t (0:A) = 0 := by rw [t,(scheme M).small 0 lt0]; exact pick0 _ _ _ _
theorem t1 : t (1:A) = cQ 3 cF := by rw [t,(scheme M).small 0 lt1]; exact pick1 _ _ _ _
theorem t2 : t (2:A) = cF := by rw [t,(scheme M).small 0 lt2]; exact pick2 _ _ _ _
theorem t3 : t (3:A) = cQ 3 0 := by rw [t,(scheme M).small 0 lt3]; exact pick3 _ _ _ _

theorem tI (a b : A) : t (cI a b) = cI (t a) (t b) := by
  rw [t,(scheme M).imp]; exact pick0 _ _ _ _
theorem tQ (i a : A) : t (cQ i a) = cQ (f i) (t a) := by
  rw [t,(scheme M).box]; exact pick1 _ _ _ _
theorem tM (a b : A) : t (cM a b) = if a=b then diag (f a) else cM (f b) (f a) := by
  rw [t,(scheme M).mem]; exact pick2 _ _ _ _
theorem tE (a b : A) : t (cE a b) = eqTag (f a) (f b) := by
  rw [t,(scheme M).eqn]; exact pick3 _ _ _ _
theorem tD (a : A) : t (cM a a) = diag (f a) := by rw [tM,ite_eq_left rfl]

theorem f_ne1 (a : A) : f a ≠ 1 := (away (largeI _ _)).1
theorem f_ne3 (a : A) : f a ≠ 3 := (away (largeI _ _)).2
theorem f_fresh (a : A) : cUsesVarA (f a) (t a) = 0 :=
  cUsesVarA_of_le (left_le_cIP (t a) cF)

#print axioms defT
#print axioms tM
#print axioms tE
end NightPA.Back
