import TickComplete
import TickStartup
import JCEnumSoundnessBase

/-!
Equivalence for the Chime command machine in PA. The certificate targeted by
the single halting test has final code 1. The index i in the invariant proof
may be any element of the model.
-/
open FirstOrder FirstOrder.Language
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.Zf173
namespace ZfcIndependentTm.Sigma1.J168
section
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem nightInvDef (a b : A) :
    Definable1 A (fun i => CStoreProofInv A hPA (decodeCStoreA A (betaA A a b i))) := by
  have f := pa_definableFun1_cFst hPA
  have s := pa_definableFun1_cSnd hPA
  have z : DefinableFun1 A (betaA A a b) :=
    pa_definableFun1_beta hPA (DefinableFun1.const a) (DefinableFun1.const b) DefinableFun1.id
  have m := s.comp (s.comp z)
  unfold CStoreProofInv
  refine Definable1.and ?_ ?_
  · exact (Definable1.eq_const_right (c := zeroA A) (f.comp z)).not
  exact (Definable1.comp_fun (pa_definable1_cProofSwA hPA) (f.comp m)).and
    ((Definable1.comp_fun (pa_definable1_cProofSwA hPA) (s.comp (s.comp (s.comp m)))).and
       (Definable1.comp_fun (pa_definable1_cStackAllProofA hPA) (f.comp (s.comp m))))

theorem nightReachesInv {k a b : A} {st t : CStoreA A}
    (hr : ArithCEnumReaches A k a b st t) (h0 : CStoreProofInv A hPA st) :
    CStoreProofInv A hPA t := by
  have d : Definable1 A (fun i => leA A i k →
      CStoreProofInv A hPA (decodeCStoreA A (betaA A a b i))) :=
    (Definable1.le_funs DefinableFun1.id (DefinableFun1.const k)).imp (nightInvDef hPA a b)
  have h : ∀ i : A, leA A i k → CStoreProofInv A hPA (decodeCStoreA A (betaA A a b i)) := by
    refine pa_induction hPA d ?_ ?_
    · intro _
      rwa [hr.1,pa_decodeCStoreA_encode hPA]
    intro i ih hs
    have hi : ltA A i k := by
      obtain ⟨e,he⟩ := hs
      exact ⟨e,by rw [pa_add_succ hPA,← pa_succ_add hPA,he]⟩
    have step := hr.2.1 i hi
    unfold ArithCEnumStepCode at step
    have key := cStoreProofInv_step hPA (ih ((pa_lt_iff_le_and_ne hPA).mp hi).1)
    rw [step] at key
    exact key
  have out := h k (pa_le_refl hPA k)
  rwa [hr.2.2,pa_decodeCStoreA_encode hPA] at out

theorem nightInconsistentOfHalts (hh : ArithCEnumHalts A) : CInconsistentA A := by
  obtain ⟨_,_,_,_,hr,he⟩ := hh
  have key := cStoreProofInv_step hPA (nightReachesInv hPA hr (cStoreProofInv_init hPA))
  rw [he] at key
  exact key

end

theorem nightCommandIff {M : Type} [PAStructure M] [PAModel M] :
    ArithCEnumHalts (PAM M) ↔ CInconsistentA (PAM M) :=
  ⟨nightInconsistentOfHalts pam_models_PA,tickHaltsOfInconsistent⟩

theorem nightColdIff {M : Type} [PAStructure M] [PAModel M] :
    ArithCColdHalts (PAM M) ↔ CProofA (PAM M) (ofNatA (PAM M) 1) :=
  (cColdStoreA_halts_iff pam_models_PA).trans nightCommandIff

#print axioms nightReachesInv
#print axioms cColdStoreA_no_early_halt
#print axioms nightCommandIff
#print axioms nightColdIff
end ZfcIndependentTm.Sigma1.J168
