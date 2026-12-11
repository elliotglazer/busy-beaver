import MRaw
import OpenNightTr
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

def Mark (w : World P) : Prop := inc (T 0) (T 1) w ∧ ¬inc (T 0) (T 2) w
def marker : A := both (negCode 0 (L (T 0) (T 1))) (L (T 0) (T 2))

/-- The remaining frame properties used by the forward logical reduction. -/
structure Fields (P : A → Prop) : Prop where
  start : ∀ _w : World P, ∃ v : World P, Mark v
  commute : ∀ (x y h : A) (w : World P), Good x → Good y →
    w.has (Q x (Q y (val (tr h)))) → w.has (Q y (Q x (val (tr h))))
  copyStep : ∀ (x y u : A) (w v : World P), u ≠ x → u ≠ y → Good x → Good u →
    cp x y w → rel u w v → (inc x u v ↔ inc y u v) ∧ (inc u x v ↔ inc u y v)
  bilateral : ∀ (x y u : A) (w : World P), u ≠ x → u ≠ y → cp x y w → w.has x →
    (inc x u w ↔ inc y u w) ∧ (inc u x w ↔ inc u y w)
  testStable : ∀ (a d h : A) (w v : World P), a ≠ d → a ≠ h → rel (idx a) w v →
    w.has (val (trTester (idx d) (idx h))) → v.has (val (trTester (idx d) (idx h)))
  restore : ∀ (a d h : A) (w : World P), a ≠ d → a ≠ h → Mark w →
    ∃ v, rel (idx a) w v ∧ B (idx h) (idx a) (fun s => s.has (val (tr a))) v ∧
      H (idx h) (idx d) (idx a) (fun s => s.has (val (tr a))) v

end Mid
