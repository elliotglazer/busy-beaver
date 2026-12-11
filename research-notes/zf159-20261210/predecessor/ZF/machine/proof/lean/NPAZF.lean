import NPAHull
import Cryptids.Semantics.PA.Zf173.Link4

noncomputable section
namespace NightPA
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M

theorem toOriginal (h : J168.CInconsistentA A) : CInconsistentA A := by
  simp only [CInconsistentA,J168.CInconsistentA,ofNatA_pam,Nat.cast_one] at h ⊢
  exact Back.originalOfNight h

/-- The converse direction of logical calibration. No hypothesis about
    the standardness of numbers or of any proof certificate is made. -/
theorem toZF (h : J168.CInconsistentA A) : MZFInconsistent M :=
  mzfInconsistent_iff_cInconsistentA.mpr (toOriginal h)

theorem proofToZF (h : J168.CProofA A 1) : MZFInconsistent M := by
  apply toZF
  simpa only [J168.CInconsistentA,ofNatA_pam,Nat.cast_one] using h

#print axioms toOriginal
#print axioms toZF
#print axioms proofToZF
end NightPA
