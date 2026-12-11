import NPAZF
import NightCmd

noncomputable section
namespace NightPA
open ConjectureMachines ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M

theorem commandsToZF (h : J168.ArithCEnumHalts A) : MZFInconsistent M :=
  toZF (J168.nightCommandIff.mp h)

theorem coldToZF (h : J168.ArithCColdHalts A) : MZFInconsistent M :=
  toZF (J168.nightColdIff.mp h)

#print axioms commandsToZF
#print axioms coldToZF
end NightPA
