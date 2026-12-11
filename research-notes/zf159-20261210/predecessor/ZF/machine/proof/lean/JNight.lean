import JShape
import JCEnumSoundnessArith
import NightCmd
import JLiteral

namespace Chime161
open ConjectureMachines
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1

theorem evaluated (M : Type) [PAStructure M] [PAModel M] :
    mHalts M machine ↔ J168.CInconsistentA (PAM M) :=
  (mHalts_iff_sigma1Halts compat).trans
    ((J168.jrecordMachine_sigma1Halts_iff_rmHalts pam_models_PA).trans
      ⟨J168.cInconsistentA_of_rmHalts pam_models_PA,
       fun hc => J168.arithRMHalts_of_cEnumHaltsA pam_models_PA
         (J168.tickHaltsOfInconsistent hc)⟩)

theorem ordinary : Halts machine ↔ J168.CInconsistentA (PAM ℕ) :=
  std.trans (evaluated ℕ)

theorem cold (M : Type) [PAStructure M] [PAModel M] :
    mHalts M machine ↔ J168.ArithCColdHalts (PAM M) :=
  (evaluated M).trans J168.nightColdIff.symm

#print axioms evaluated
#print axioms ordinary
#print axioms cold
end Chime161
