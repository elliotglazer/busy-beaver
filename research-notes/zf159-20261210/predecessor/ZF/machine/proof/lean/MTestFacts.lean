import MFields
import SPACode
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

theorem cleanTester (k : SPA.CodeKit M) (d h : A) : k.clean (trTester (idx d) (idx h)) := by
  have u := cleanTr k (E d h)
  rw [trE,trNot,k.cleanI] at u
  exact u.1

theorem safeTester (d h : A) : Safe (trTester (idx d) (idx h)) := by
  have u := safeTr (E d h)
  rw [trE,trNot,safeI] at u
  exact u.1

theorem unusedTester {a d h : A} (ad : a ≠ d) (ah : a ≠ h) :
    cUsesVarA (idx a) (trTester (idx d) (idx h)) = 0 := by
  have u := unusedTrOfUnused a (E d h) ((cUsesVarA_cEA _ _ _).mpr ⟨ad,ah⟩)
  rw [trE,trNot,cUsesVarA_cIA] at u
  exact u.1

theorem nfTester (k : SPA.CodeKit M) {a d h : A} (ad : a ≠ d) (ah : a ≠ h) :
    k.nf (idx a) (trTester (idx d) (idx h)) :=
  k.nfOfUnused _ _ (cleanTester k d h) (unusedTester ad ah)

theorem testStableOfVac (k : SPA.CodeKit M)
    (vac : ∀ (i p : A) (w v : World P), Good i → k.clean p → Safe p → k.nf i p →
      rel i w v → w.has (val p) → v.has (val p))
    (a d h : A) (w v : World P) (ad : a ≠ d) (ah : a ≠ h) (e : rel (idx a) w v) :
    w.has (val (trTester (idx d) (idx h))) → v.has (val (trTester (idx d) (idx h))) :=
  vac _ _ w v (goodIdx a) (cleanTester k d h) (safeTester d h) (nfTester k ad ah) e

#print axioms cleanTester
#print axioms unusedTester
#print axioms testStableOfVac
end Mid
