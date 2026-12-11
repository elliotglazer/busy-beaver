import MHCode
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
local notation "K" => SPA.codeKit M
set_option maxRecDepth 4096

namespace HullAux
def Free (i p : A) := (K).nf i p

theorem Free.imp {i p q : A} (h : Free i p) (g : Free i q) : Free i (I p q) :=
  ((K).nfI i _ _).mpr ⟨h,g⟩
theorem Free.box {i p : A} (h : Free i p) (j : A) : Free i (Q j p) :=
  ((K).nfQ i _ _).mpr (.inr h)
theorem freeBox (i p : A) : Free i (Q i p) :=
  ((K).nfQ i _ _).mpr (.inl rfl)
theorem Free.neg {i p : A} (h : Free i p) : Free i (trNot p) := h.imp (nfF i)
theorem Free.con {i p q : A} (h : Free i p) (g : Free i q) : Free i (Con p q) :=
  (h.imp g.neg).neg
theorem Free.poss {i p : A} (h : Free i p) (j : A) : Free i (Poss j p) := (h.neg.box j).neg
theorem freePoss (i p : A) : Free i (Poss i p) := (freeBox i _).neg
theorem freePos {i a b : A} (ia : i ≠ a) (ib : i ≠ b) : Free i (Pos a b) :=
  (show Free i (L a b) from ((K).nfM i _ _).mpr ⟨ia,ib⟩).neg
theorem Free.slice {i p x a : A} (h : Free i p) (ia : i ≠ a) (ix : i ≠ x) :
    Free i (slice p x a) :=
  h.con ((freePos ia ix).imp ((h.imp (freePos ia ix)).box x))
theorem Free.bCode {i p x c : A} (h : Free i p) (ix : i ≠ x) (ic : i ≠ c) :
    Free i (bCode p x c) := (h.imp ((h.con (freePos ix ic)).poss x)).box x
theorem freeU {i x y z : A} (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) :
    Free i (uCode x y z) := ((freePos iz iy).imp (freePos iz ix)).box z
theorem Free.alt {i p x y c z : A} (h : Free i p) (ix : i ≠ x) (ic : i ≠ c)
    (hu : Free i (uCode x y z)) : Free i (altCode p x y c z) :=
  ((freePos ix ic).imp ((h.con ((hu.imp (h.bCode ix ic)).box y)).poss y)).box x
theorem Free.hull {i p x y z : A} (h : Free i p) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) :
    Free i (hullCode p x y z) :=
  ((h.bCode ix iz).con (h.alt ix iz (freeU ix iy iz))).poss z
theorem freeHull (p x y z : A) : Free x (hullCode p x y z) :=
  ((freeBox x _).con (freeBox x _)).poss z

#print axioms Free.hull
#print axioms freeHull
end HullAux
end Mid
