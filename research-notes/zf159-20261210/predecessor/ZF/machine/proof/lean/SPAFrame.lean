import SPAVac
import SPAOld
import Cryptids.Semantics.PA.Zf173.InternalCGB2HilbertTmpl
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

abbrev pos1 (u x y : A) := cI (cMt x u) (cMt y u)
abbrev pos2 (u x y : A) := cI (cMt u x) (cMt u y)
abbrev neg1 (u x y : A) := cI (cM u y) (cM u x)
abbrev neg2 (u x y : A) := cI (cM y u) (cM x u)
abbrev predicateD (u x y : A) := cI (cQ u (neg1 u x y)) (neg (cQ u (neg2 u x y)))
abbrev tagD (x y : A) := cQ 3 (predicateD 1 x y)

theorem threeNeOne : (3 : A) ≠ 1 := by
  have hn : ((3 : ℕ) : A) ≠ ((1 : ℕ) : A) := fun e => (by decide : (3 : ℕ) ≠ 1) (natCast_inj_pam.mp e)
  simpa only [Nat.cast_one,Nat.cast_ofNat] using hn

theorem smallCases {c : A} (hc : c < 4) : c = 0 ∨ c = 1 ∨ c = cF ∨ c = 3 := by
  obtain ⟨n,hn,rfl⟩ := (lt_natCast_iff (n := 4)).mp (by simpa only [Nat.cast_ofNat] using hc)
  rw [cFA_pam_eqR]
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp

namespace CodeKit
variable (k : CodeKit M)

theorem cleanF : k.clean cF := by
  have h : cF < 4 := by
    rw [cFA_pam_eqR]
    simpa only [Nat.cast_ofNat] using (natCast_lt_iff (M := M)).mpr (by decide : (2 : ℕ) < 4)
  exact (k.cleanSmall h).mpr (.inr rfl)

theorem cleanZero : k.clean 0 := by
  have h : (0 : A) < 4 := by
    simpa only [Nat.cast_zero,Nat.cast_ofNat] using (natCast_lt_iff (M := M)).mpr (by decide : (0 : ℕ) < 4)
  exact (k.cleanSmall h).mpr (.inl rfl)

theorem clean1 {x y : A} (hx : x ≠ 1) (hy : y ≠ 1) : k.clean (cQ 1 (neg1 1 x y)) :=
  (k.cleanQ _ _).mpr ((k.cleanI _ _).mpr ⟨(k.cleanM _ _).mpr hy.symm,(k.cleanM _ _).mpr hx.symm⟩)

theorem clean2 {x y : A} (hx : x ≠ 1) (hy : y ≠ 1) : k.clean (cQ 1 (neg2 1 x y)) :=
  (k.cleanQ _ _).mpr ((k.cleanI _ _).mpr ⟨(k.cleanM _ _).mpr hy,(k.cleanM _ _).mpr hx⟩)

theorem cleanD {x y : A} (hx : x ≠ 1) (hy : y ≠ 1) : k.clean (predicateD 1 x y) :=
  (k.cleanI _ _).mpr ⟨k.clean1 hx hy,(k.cleanI _ _).mpr ⟨k.clean2 hx hy,k.cleanF⟩⟩

theorem cleanTag {f : PAM M → PAM M} (g : Tag f) (a : A) : k.clean (f a) := by
  have hd : PADef1 (fun c : A => k.clean (f c)) := k.defClean (g.defF (paFun_proj (0 : Fin 1)))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a
  · intro c hc
    rcases smallCases hc with rfl|rfl|rfl|rfl
    · rw [g.f0]; exact k.cleanZero
    · rw [g.f1]; exact (k.cleanQ _ _).mpr k.cleanF
    · rw [g.f2]; exact k.cleanF
    · rw [g.f3]; exact (k.cleanQ _ _).mpr k.cleanZero
  · intro b c ib ic; rw [g.fi]; exact (k.cleanI _ _).mpr ⟨ib,ic⟩
  · intro x b ib; rw [g.fq]; exact (k.cleanQ _ _).mpr ib
  · intro i j
    by_cases h : i=j
    · subst j
      have hm := (k.cleanM 1 (f i)).mpr (g.not13 i).1.symm
      rw [g.diag]; exact (k.cleanQ _ _).mpr ((k.cleanI _ _).mpr ⟨hm,hm⟩)
    · rw [g.fm _ _ h]; exact (k.cleanM _ _).mpr (fun e => h (g.inj e))
  · intro i j
    rw [g.fe]; exact (k.cleanQ _ _).mpr (k.cleanD (g.not13 i).1 (g.not13 j).1)

end CodeKit

structure Frame (P : A → Prop) (k : CodeKit M) : Prop where
  r : Rules P
  t : ∀ x a, k.clean a → P (cI (cQ x a) a)
  vac : ∀ x a, k.clean a → cUsesVarA x a = 0 → P (cI a (cQ x a))
  inst1 : ∀ z x y, z ≠ 1 → x ≠ 1 → y ≠ 1 → z ≠ x → z ≠ y →
    P (cI (cQ 1 (pos1 1 x y)) (pos1 z x y))
  inst2 : ∀ z x y, z ≠ 1 → x ≠ 1 → y ≠ 1 → z ≠ x → z ≠ y →
    P (cI (cQ 1 (pos2 1 x y)) (pos2 z x y))

variable {P : PAM M → Prop} (r : Rules P) (k : CodeKit M)

include r

theorem freshFrame (s : Fresh P) : Frame P k where
  r := r
  t := fun x a _ => allT r s x a
  vac := fun x a h g => vac r s k x a h (k.nfOfUnused x a h g)
  inst1 := fun z x y hz hx hy hzx hzy =>
    pull_box r s z 1 _ _ (s_cImp_vacQuant r _ _ _ (vm r s 1 x z hx.symm hz.symm)
      (vm r s 1 y z hy.symm hz.symm))
      (under_imp r s (fwdR r s x z 1 hzx.symm hx) (revR r s y z 1 hzy.symm hy))
  inst2 := fun z x y hz hx hy hzx hzy =>
    pull_box r s z 1 _ _ (s_cImp_vacQuant r _ _ _ (vm r s 1 z x hz.symm hx.symm)
      (vm r s 1 z y hz.symm hy.symm))
      (under_imp r s (fwdL r s x z 1 hzx.symm hx) (revL r s y z 1 hzy.symm hy))

theorem oldFrame (s : SwapQ P) : Frame P k where
  r := r
  t := fun x a h => oldInduction P r s _ (cProof_cT x a (k.isPure a h))
  vac := fun x a h g => oldInduction P r s _ (cProof_cVacQuant x a (k.isPure a h) g)
  inst1 := fun z x y _ hx hy hzx hzy => oldInduction P r s _
    (tA_qinst2 1 z x y hx hzx.symm hy hzy.symm)
  inst2 := fun z x y _ hx hy hzx hzy => oldInduction P r s _
    (tA_qinst1 1 z x y hx hzx.symm hy hzy.symm)

#print axioms CodeKit.cleanTag
#print axioms freshFrame
#print axioms oldFrame
end SPA
