import TickClock

open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.Zf173
namespace ZfcIndependentTm.Sigma1.J168

theorem tickHaltsOfInconsistent {M : Type} [PAStructure M] [PAModel M]
    (hc : CInconsistentA (PAM M)) : ArithCEnumHalts (PAM M) := by
  obtain ⟨_,ht⟩ := pa_exists_forcingTail pam_models_PA hc
  exact tickHaltsOfForcing ht

#print axioms tickHaltsOfInconsistent
end ZfcIndependentTm.Sigma1.J168
