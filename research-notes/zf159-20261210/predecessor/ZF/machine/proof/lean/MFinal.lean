import MVac
import MStart
import MConnect
import MTestFacts
import MHRestore

noncomputable section
namespace Mid
open ConjectureMachines ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
open NightPA OpenNight
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
variable {P : PAM M → Prop} (r : Rules P)
set_option maxHeartbeats 1200000

include r
theorem bases : HullBase P where
  relRefl := relRefl r
  bilateral := fun _ _ _ _ => bilateral r
  vac := vac r (SPA.codeKit M)

theorem realize : Fields P where
  start := markerAt r
  commute := commute r (SPA.codeKit M)
  copyStep := fun _ _ _ _ _ => copyStep r
  bilateral := fun _ _ _ _ => bilateral r
  testStable := testStableOfVac (SPA.codeKit M)
    (fun i p w v gi hp sp h t => (vac r _ i p w v hp sp h t (good r gi w)).mp)
  restore := restore r (bases r)

omit r in
theorem concrete (N : Type) [PAStructure N] [PAModel N] :
    Fields (J168.CProofA (PAM N)) := realize NightPA.newRules

omit r in
theorem semantic : J168.CInconsistentA A ↔ MZFInconsistent M := by
  simpa only [J168.CInconsistentA,ofNatA_pam,Nat.cast_one] using proofIffZF (concrete M)

#print axioms bases
#print axioms realize
#print axioms concrete
#print axioms semantic
end Mid
