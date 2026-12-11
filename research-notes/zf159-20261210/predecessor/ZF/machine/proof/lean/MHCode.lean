import MHPath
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
variable (l : HullBase P)

/-- The code p is a clean, safe donor formula. -/
def Ok (p : A) := (K).clean p ∧ Safe p
def Ev (p : A) (w : World P) := w.has (val p)
def Pos (x y : A) := trPos x y
def Con (p q : A) := trAnd p q
def Poss (i p : A) := trNot (Q i (trNot p))
def allInc (p x a : A) := Q x (I p (Pos a x))
def slice (p x a : A) := Con p (I (Pos a x) (allInc p x a))
def bCode (p x c : A) := Q x (I p (Poss x (Con p (Pos x c))))
def uCode (x y z : A) := Q z (I (Pos z y) (Pos z x))
def altCode (p x y c z : A) :=
  Q x (I (Pos x c) (Poss y (Con p (Q y (I (uCode x y z) (bCode p x c))))))
def hullCode (p x y z : A) := Poss z (Con (bCode p x z) (altCode p x y z z))
def Alt (x y c z : A) (p : World P → Prop) (w : World P) :=
  ∀ t, rel x w t → inc x c t → ∃ u, rel y t u ∧ p u ∧
      ∀ s, rel y u s → U x y z s → B x c p s

theorem ltF : F < 4 := by
  rw [cFA_pam_eqR]
  simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide)
theorem okF : Ok F := ⟨((K).cleanSmall ltF).mpr (.inr rfl),safeSmall ltF⟩
theorem nfF (i : A) : (K).nf i F := (K).nfSmall i ltF

theorem Ok.imp {p q : A} (h : Ok p) (g : Ok q) : Ok (I p q) :=
  ⟨((K).cleanI _ _).mpr ⟨h.1,g.1⟩,(safeI _ _).mpr ⟨h.2,g.2⟩⟩
theorem Ok.box {p i : A} (h : Ok p) (g : Good i) : Ok (Q i p) :=
  ⟨((K).cleanQ _ _).mpr h.1,(safeQ _ _).mpr ⟨g,h.2⟩⟩
theorem Ok.neg {p : A} (h : Ok p) : Ok (trNot p) := h.imp okF
theorem Ok.con {p q : A} (h : Ok p) (g : Ok q) : Ok (Con p q) := (h.imp g.neg).neg
theorem Ok.poss {p i : A} (h : Ok p) (g : Good i) : Ok (Poss i p) := (h.neg.box g).neg
theorem okPos {i j : A} (h : i ≠ j) : Ok (Pos i j) :=
  (show Ok (L i j) from ⟨((K).cleanM _ _).mpr h,safeM _ _⟩).neg
theorem Ok.allInc {p x a : A} (hp : Ok p) (gx : Good x) (ax : a ≠ x) :
    Ok (allInc p x a) := (hp.imp (okPos ax)).box gx
theorem Ok.slice {p x a : A} (hp : Ok p) (gx : Good x) (ax : a ≠ x) :
    Ok (slice p x a) := hp.con ((okPos ax).imp (hp.allInc gx ax))
theorem Ok.bCode {p x c : A} (hp : Ok p) (gx : Good x) (xc : x ≠ c) :
    Ok (bCode p x c) := (hp.imp ((hp.con (okPos xc)).poss gx)).box gx
theorem okUCode {x y z : A} (gz : Good z) (xz : x ≠ z) (yz : y ≠ z) :
    Ok (uCode x y z) := ((okPos yz.symm).imp (okPos xz.symm)).box gz
theorem Ok.altCode {p x y c z : A} (hp : Ok p) (gx : Good x) (gy : Good y) (gz : Good z)
    (xc : x ≠ c) (xz : x ≠ z) (yz : y ≠ z) : Ok (altCode p x y c z) :=
  ((okPos xc).imp ((hp.con (((okUCode gz xz yz).imp (hp.bCode gx xc)).box gy)).poss gy)).box gx
theorem Ok.hullCode {p x y z : A} (hp : Ok p) (gx : Good x) (gy : Good y) (gz : Good z)
    (xz : x ≠ z) (yz : y ≠ z) : Ok (hullCode p x y z) :=
  ((hp.bCode gx xz).con (hp.altCode gx gy gz xz xz yz)).poss gz

include r
theorem evI (p q : A) (w : World P) : Ev (I p q) w ↔ (Ev p w → Ev q w) := by
  simp only [Ev,valI,imp r]
theorem evQ (x p : A) (w : World P) : Ev (Q x p) w ↔ ∀ v, rel x w v → Ev p v := by
  simp only [Ev,valQ,box r]
theorem evInc (x y : A) (w : World P) : Ev (Pos x y) w ↔ inc x y w := by
  unfold Ev Pos trPos trNot
  rw [valI,valF,valM]
  exact neg r _ 0 _
theorem evCon (p q : A) (w : World P) : Ev (Con p q) w ↔ Ev p w ∧ Ev q w := by
  unfold Ev Con trAnd trNot
  simp only [valI,valF]
  exact bothEval r _ _ _
theorem evPoss (i p : A) (w : World P) :
    Ev (Poss i p) w ↔ ∃ v, rel i w v ∧ Ev p v := by
  unfold Ev Poss trNot
  simp only [valI,valF,valQ]
  exact diaEval r _ _ _
theorem evAllInc (p x a : A) (w : World P) :
    Ev (allInc p x a) w ↔ ∀ v, rel x w v → Ev p v → inc a x v := by
  simp only [allInc,evQ r,evI r,evInc r]
theorem evSlice (p x a : A) (w : World P) :
    Ev (slice p x a) w ↔ Ev p w ∧ (inc a x w → Ev (allInc p x a) w) := by
  rw [slice,evCon r,evI r,evInc r]
theorem evB (p x c : A) (w : World P) : Ev (bCode p x c) w ↔ B x c (Ev p) w := by
  simp only [bCode,evQ r,evI r,evPoss r,evCon r,evInc r,B]
theorem evU (x y z : A) (w : World P) : Ev (uCode x y z) w ↔ U x y z w := by
  simp only [uCode,evQ r,evI r,evInc r,U]
theorem evAlt (p x y c z : A) (w : World P) :
    Ev (altCode p x y c z) w ↔ Alt x y c z (Ev p) w := by
  simp only [altCode,evQ r,evI r,evInc r,evPoss r,evCon r,evU r,evB r,Alt]
theorem evHull (p x y z : A) (w : World P) :
    Ev (hullCode p x y z) w ↔ ∃ v, rel z w v ∧ B x z (Ev p) v ∧ H x y z (Ev p) v := by
  simp only [hullCode,evPoss r,evCon r,evB r,evAlt r,Alt,H]

include l
theorem keep {i p : A} {w v : World P} (hp : Ok p) (h : (K).nf i p)
    (e : rel i w v) (g : Good i) : Ev p w ↔ Ev p v :=
  l.vac i p w v hp.1 hp.2 h e (good r g w)

#print axioms evHull
#print axioms Ok.hullCode
end HullAux
end Mid
