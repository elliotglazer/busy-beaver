import NPACold

noncomputable section
namespace NightPA
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M

/-- The canonical forward proof can use CProofA at literal numeral 1. -/
theorem coldIffZF
    (hf : MZFInconsistent M → J168.CProofA A 1) :
    J168.ArithCColdHalts A ↔ MZFInconsistent M := by
  refine ⟨coldToZF, fun h => J168.nightColdIff.mpr ?_⟩
  simpa only [ofNatA_pam,Nat.cast_one] using hf h

/-- This one-sided PA implication requires only the physical-to-command direction. -/
theorem calibrateBack {n : ℕ} [NeZero n] (tm : Machine n 2)
    (hm : ∀ (N : Type) [PAStructure N] [PAModel N],
      mHalts N tm → J168.ArithCColdHalts (PAM N)) :
    PAProvable ((paHalts tm).imp paZFInconsistent) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro N p q v
  rw [← PAM.holdsIn_iff_raw (fun x => ⟨v x⟩)]
  simp only [PAFormula.HoldsIn,paHalts_holdsIn_iff,paZFInconsistent_holdsIn_iff]
  exact fun h => coldToZF (hm N h)

/-- This conditional bridge lists the two outstanding inputs explicitly.
    The first is a physical machine equivalence in PA models, the second
    is a forward logical interpretation. -/
theorem calibrateBoth {n : ℕ} [NeZero n] (tm : Machine n 2)
    (hm : ∀ (N : Type) [PAStructure N] [PAModel N],
      mHalts N tm ↔ J168.ArithCColdHalts (PAM N))
    (hf : ∀ (N : Type) [PAStructure N] [PAModel N],
      MZFInconsistent N → J168.CProofA (PAM N) 1) :
    PAProvable ((paHalts tm).iff paZFInconsistent) := by
  rw [paProvable_iff_holdsIn_all_models]
  intro N p q v
  have he := (hm N).trans (coldIffZF (hf N))
  rw [← PAM.holdsIn_iff_raw (fun x => ⟨v x⟩)]
  simp only [PAFormula.HoldsIn,paHalts_holdsIn_iff,paZFInconsistent_holdsIn_iff]
  exact ⟨he.mp,he.mpr⟩

#print axioms coldIffZF
#print axioms calibrateBack
#print axioms calibrateBoth
end NightPA
