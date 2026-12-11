import MForward
import NPABridge

noncomputable section
namespace Mid
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M

theorem proofIffZF (f : Fields (J168.CProofA A)) :
    J168.CProofA A 1 ↔ MZFInconsistent M :=
  ⟨NightPA.proofToZF,machineFromZF f⟩

theorem coldIffZF (f : Fields (J168.CProofA A)) :
    J168.ArithCColdHalts A ↔ MZFInconsistent M :=
  NightPA.coldIffZF (machineFromZF f)

theorem calibrate {n : ℕ} [NeZero n] (tm : Machine n 2)
    (hm : ∀ (N : Type) [PAStructure N] [PAModel N],
      mHalts N tm ↔ J168.ArithCColdHalts (PAM N))
    (hf : ∀ (N : Type) [PAStructure N] [PAModel N], Fields (J168.CProofA (PAM N))) :
    PAProvable ((paHalts tm).iff paZFInconsistent) :=
  NightPA.calibrateBoth tm hm (fun N _ _ => machineFromZF (hf N))

#print axioms proofIffZF
#print axioms coldIffZF
#print axioms calibrate
end Mid
