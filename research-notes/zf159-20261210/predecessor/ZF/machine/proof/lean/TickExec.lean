import TickBase
import JCProofArith

open FirstOrder FirstOrder.Language
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open Tick166
namespace ZfcIndependentTm.Sigma1.J168
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
noncomputable section

def Bad (c w : A) : Prop :=
  ∃ (m : CMemA A) (k a b : A), ArithCEnumReaches A k a b (cInitStoreA A) ⟨c,w,m⟩

private theorem dPair {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair pam_models_PA) hf hg

theorem defBad : Rel (Bad (M := M)) := by
  intro f g hf hg
  have hPA := pam_models_PA (M := M)
  have he : Definable1 A (fun x => ∃ k a b z : A, ArithCEnumReaches A k a b
      (cInitStoreA A) ⟨f x,g x,decodeCMemA A z⟩) := by
    apply dEx
    apply dEx
    apply dEx
    apply dEx
    have dk := (((dS (M := M)).comp dF).comp dF).comp dF
    have da := ((dS (M := M)).comp dF).comp dF
    have db := (dS (M := M)).comp dF
    have df := (((hf.comp dF).comp dF).comp dF).comp dF
    have dg := (((hg.comp dF).comp dF).comp dF).comp dF
    have h := pa_definable1_arithCEnumReaches hPA dk da db
      (DefinableFun1.const (encodeCStoreA A (cInitStoreA A))) (dPair df (dPair dg dS))
    refine Definable1.equiv (fun x => ?_) h
    rw [pa_decodeCStoreA_encode hPA]
    simp only [decodeCStoreA, cFstA, cSndA, pa_cUnpair_cPair hPA]
  refine Definable1.equiv (fun x => ?_) he
  constructor
  · rintro ⟨m,k,a,b,h⟩
    exact ⟨k,a,b,encodeCMemA A m,by rw [pa_decodeCMemA_encode hPA]; exact h⟩
  · rintro ⟨k,a,b,z,h⟩
    exact ⟨_,k,a,b,h⟩

theorem badSeed : Bad (6 : A) 0 := by
  have hPA := pam_models_PA (M := M)
  obtain ⟨a,b,_,hb⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
    (encodeCStoreA A (cInitStoreA A))
  refine ⟨(cInitStoreA A).mem,zeroA A,a,b,hb,?_,?_⟩
  · exact fun i hi => False.elim (pa_not_lt_zero hPA i hi)
  · rw [hb]
    simp only [cInitStoreA, ofNatA_pam, zeroA_pam, Nat.cast_ofNat]

theorem badStep (hn : ¬ ArithCEnumHalts A) {c w : A} (hb : Bad c w) :
    ∃ (u : A) (m m' : CMemA A),
    cStepPlA A (if w = zeroA A then pairC A (zeroA A) c else subA A w (ofNatA A 1)) m =
      some (u,m') ∧ Bad (if w = zeroA A then c else succA A c) u := by
  have hPA := pam_models_PA (M := M)
  obtain ⟨m,k,a,b,h⟩ := hb
  cases hp : cStepPlA A
      (if w = zeroA A then pairC A (zeroA A) c else subA A w (ofNatA A 1)) m with
  | none =>
    exact False.elim (hn ⟨k,a,b,_,h,by simp only [cEnumStepA,hp]⟩)
  | some v =>
    obtain ⟨u,m'⟩ := v
    have hs : cEnumStepA A ⟨c,w,m⟩ = some ⟨if w = zeroA A then c else succA A c,u,m'⟩ := by
      simp only [cEnumStepA,hp]
    obtain ⟨_,_,h1⟩ := arithCEnumStep_single_step hPA hs
    obtain ⟨_,_,h2⟩ := arithCEnumReaches_trans hPA h h1
    exact ⟨u,m,m',hp,m',_,_,_,h2⟩

theorem badPos (hn : ¬ ArithCEnumHalts A) {c x : A} (hb : Bad c (x+1)) :
    ∃ (u : A) (m m' : CMemA A), cStepPlA A x m = some (u,m') ∧ Bad (c+1) u := by
  rw [← succA_pam] at hb
  have hPA := pam_models_PA (M := M)
  simpa only [ite_eq_right (pa_succ_ne_zero hPA x), pa_sub_succ_one hPA, succA_pam c]
    using badStep hn hb

theorem tickHaltsOfTail {q c : A} (hb : Bad c q) (ht : ∀ m : CMemA A, TailExecNone A q m) :
    ArithCEnumHalts A := by
  have hPA := pam_models_PA (M := M)
  obtain ⟨m,_,_,_,hr⟩ := hb
  obtain ⟨k,_,_,w,mk,htr,he⟩ := ht m
  obtain ⟨a,b,hreach⟩ := pa_cEnumReaches_of_tailReaches hPA htr c
  rw [pa_decodeCMemA_encode hPA] at hreach
  refine arithCEnumHalts_of_reach hPA hr ⟨k,a,b,_,hreach,?_⟩
  simp only [cEnumStepA, ite_eq_right (pa_succ_ne_zero hPA w), pa_sub_succ_one hPA, he]

#print axioms defBad
#print axioms badStep
#print axioms tickHaltsOfTail
end
end ZfcIndependentTm.Sigma1.J168
