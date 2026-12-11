import SPAModal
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

/-- A first-order invariant replacing induction over modal paths. -/
def Supports (P : A → Prop) (x y e : A) := ∀ u, u ≠ x → u ≠ y →
    eqAt P e (cMt x u) (cMt y u) ∧ eqAt P e (cMt u x) (cMt u y)

variable {P : PAM M → Prop} (r : Rules P) (s : Fresh P)

set_option linter.unusedSectionVars false in
theorem supportsSymm {x y e : A} (h : Supports P x y e) : Supports P y x e := by
  intro u hv hu
  obtain ⟨a,b⟩ := h u hu hv
  exact ⟨And.symm a,And.symm b⟩

include r in
theorem defEqAt {k : ℕ} {a b e : (Fin k → A) → A}
    (he : PAFunN k e) (ha : PAFunN k a) (hb : PAFunN k b) :
    PADefN k (fun xs => eqAt P (e xs) (a xs) (b xs)) :=
  paDef_and (r.defP (paFun_cIA he (paFun_cIA ha hb))) (r.defP (paFun_cIA he (paFun_cIA hb ha)))

theorem defMt {k : ℕ} {a b : (Fin k → A) → A} (ha : PAFunN k a) (hb : PAFunN k b) :
    PAFunN k (fun xs => cMt (a xs) (b xs)) :=
  paFun_cIA (paFun_cMA hb ha) (paFun_cFA k)

include r in
theorem defSupports {k : ℕ} (x y : A) {e : (Fin k → A) → A} (he : PAFunN k e) :
    PADefN k (fun xs => Supports P x y (e xs)) := by
  have v := paFun_proj (M := M) (Fin.last k)
  have eh := paFun_weaken he
  refine paDefN_congr (fun xs => ?_) (paDef_all (paDef_imp (paDef_not (paDef_eq v (paFun_const x)))
    (paDef_imp (paDef_not (paDef_eq v (paFun_const y))) (paDef_and
      (defEqAt r eh (defMt (paFun_const x) v) (defMt (paFun_const y) v))
      (defEqAt r eh (defMt v (paFun_const x)) (defMt v (paFun_const y)))))))
  simp only [Fin.snoc_last,Fin.init_snoc,Supports,ne_eq]

include r s

theorem supportsCopy (x y : A) : Supports P x y (cop x y) := by
  intro u hx hy
  exact ⟨⟨fwdL r s u x y hx hy,revL r s u x y hx hy⟩,
         ⟨fwdR r s u x y hx hy,revR r s u x y hx hy⟩⟩

/-- Lift one implication through the z-diamond. The guard protects the diamond
    itself when replacing the third coordinate by an untouched label v. -/
theorem nextAtom (x y z u e : A) (a b : A → A) (hzx : z ≠ x) (hzy : z ≠ y)
    (h0 : ∀ v, v ≠ x → v ≠ y → P (cI e (cI (a v) (b v))))
    (ha : ∀ v i, i ≠ x → i ≠ v → stable P i (a v))
    (hb : ∀ v i, i ≠ y → i ≠ v → stable P i (b v))
    (fa : ∀ v, v ≠ x → P (cI (cop u v) (cI (a u) (a v))))
    (fb : ∀ v, v ≠ y → P (cI (cop u v) (cI (b v) (b u)))) :
    P (cI (dia z e) (cI (a u) (b u))) := by
  obtain ⟨v, hv, hg⟩ := highGuard r s (max (max x y) (max z u)) (dia z e)
  obtain ⟨hxy,hzu⟩ := max_lt_iff.mp hv
  have hvx := ne_of_gt (max_lt_iff.mp hxy).1
  have hvy := ne_of_gt (max_lt_iff.mp hxy).2
  have hzv := ne_of_lt (max_lt_iff.mp hzu).1
  have hvu := ne_of_gt (max_lt_iff.mp hzu).2
  have h1 : P (cI (dia z e) (cI (a v) (b v))) :=
    (adj r s z e _).mp (s_cComp r (h0 v hvx hvy)
      (s_cImp_vacQuant r _ _ _ (ha v z hzx hzv) (hb v z hzy hzv)))
  refine pull r s u v _ _ hg (s_cImp_vacQuant r _ _ _ (ha u v hvx hvu) (hb u v hvy hvu)) ?_
  have h2 := under_imp r s (fa v hvx) (fb v hvy)
  exact s_cComp r h2 (r.mp (s_cB r _ _ _) h1)

theorem nextL (x y z u e : A) (hzx : z ≠ x) (hzy : z ≠ y)
    (hu : u ≠ x) (hv : u ≠ y) (he : Supports P x y e) :
    P (cI (dia z e) (cI (cMt x u) (cMt y u))) :=
  nextAtom r s x y z u e (cMt x) (cMt y) hzx hzy
    (fun v h g => (he v h g).1.1) (fun v i => vm r s i x v) (fun v i => vm r s i y v)
    (fun v h => fwdR r s x u v hu.symm h.symm) (fun v h => revR r s y u v hv.symm h.symm)

theorem nextR (x y z u e : A) (hzx : z ≠ x) (hzy : z ≠ y)
    (hu : u ≠ x) (hv : u ≠ y) (he : Supports P x y e) :
    P (cI (dia z e) (cI (cMt u x) (cMt u y))) :=
  nextAtom r s x y z u e (fun v => cMt v x) (fun v => cMt v y) hzx hzy
    (fun v h g => (he v h g).2.1) (fun v i h g => vm r s i v x g h) (fun v i h g => vm r s i v y g h)
    (fun v h => fwdL r s x u v hu.symm h.symm) (fun v h => revL r s y u v hv.symm h.symm)

theorem supportsDia {x y z e : A} (hzx : z ≠ x) (hzy : z ≠ y) (he : Supports P x y e) :
    Supports P x y (dia z e) := by
  intro u hx hy
  exact ⟨⟨nextL r s x y z u e hzx hzy hx hy he,
           nextL r s y x z u e hzy hzx hy hx (supportsSymm he)⟩,
         ⟨nextR r s x y z u e hzx hzy hx hy he,
           nextR r s y x z u e hzy hzx hy hx (supportsSymm he)⟩⟩

#print axioms defSupports
#print axioms supportsDia
end SPA
