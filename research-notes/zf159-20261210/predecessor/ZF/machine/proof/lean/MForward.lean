import MEmbed
import Cryptids.Semantics.PA.Zf173.Link4
noncomputable section
namespace Mid
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "I" => cIA A
local notation "Q" => cQA A
local notation "E" => cEA A
local notation "L" => cMA A
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1500000
open OpenNight
local notation "F" => cFA A
set_option maxRecDepth 4096
open ConjectureMachines
variable (s : Fields P)
include r s

theorem fromZF (h : MZFInconsistent M) : P 1 := by
  have hc : CProofA A 1 := by
    simpa only [CInconsistentA,ofNatA_pam,Nat.cast_one] using
      mzfInconsistent_iff_cInconsistentA.mp h
  exact fromOld r s hc

omit r s in
theorem machineFromZF (f : Fields (J168.CProofA A)) (h : MZFInconsistent M) :
    J168.CProofA A 1 := fromZF newRules f h

#print axioms fromZF
#print axioms machineFromZF
end Mid
