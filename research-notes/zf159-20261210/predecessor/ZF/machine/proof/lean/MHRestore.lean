import MHUpgrade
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

variable (l : HullBase P)
include r l
namespace HullAux

/-- At the prescribed x-copy, improve both conditions before moving
    them. Each improved code starts with Q x and so is free of x. -/
theorem takeHullAt {p x y z a c : A} {v u : World P}
    (hp : Ok p) (nz : Free z p) (gx : Good x) (gy : Good y) (gz : Good z)
    (ax : a ≠ x) (az : a ≠ z)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (cv : v.has c) (cc : ∀ s : World P, off c s ↔ Ev (slice p x a) s)
    (f : rel x v u)
    (bh : B x c (off c) u) (ph : H x y c (off c) u) : Ev (hullCode p x y z) v := by
  have bu := improveB r l hp gx xc ax cc bh
  have pu := improveH r l hp nz gx gy gz ax az xc yc xz yz cz cc ph
  have bv := (keep r l (hp.bCode gx xc) (freeBox x _) f gx).mpr
    ((evB r p x c u).mpr bu)
  have pv := (keep r l (hp.altCode gx gy gz xc xz yz) (freeBox x _) f gx).mpr
    ((evAlt r p x y c z u).mpr pu)
  obtain ⟨t,s,e⟩ := copy r c z v
  have bt := (evB r p x c t).mp
    ((keep r l (hp.bCode gx xc) (nz.bCode xz.symm cz.symm) s gz).mp bv)
  have azero : Free z (altCode p x y c z) :=
    nz.alt xz.symm cz.symm (freeBox z _)
  have pt := (evAlt r p x y c z t).mp
    ((keep r l (hp.altCode gx gy gz xc xz yz) azero s gz).mp pv)
  have ct := keepActive r l (hp.slice gx ax) (nz.slice az.symm xz.symm) cc gz s cv
  exact (evHull r _ _ _ _ v).mpr
    ⟨t,s,changeOuter r l gx gy ct xc yc xz yz e bt pt⟩

theorem takeHull {p x y z a c : A} {v : World P}
    (hp : Ok p) (nz : Free z p) (gx : Good x) (gy : Good y) (gz : Good z)
    (ax : a ≠ x) (az : a ≠ z)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (cv : v.has c) (cc : ∀ s : World P, off c s ↔ Ev (slice p x a) s)
    (bh : B x c (off c) v) (ph : H x y c (off c) v) : Ev (hullCode p x y z) v :=
  takeHullAt r l hp nz gx gy gz ax az xc yc xz yz cz cv cc (l.relRefl x v) bh ph

/-- No requirement that x and y are distinct. The marker is used for the
    initial gap only. Vacuity needs no marker preservation on later moves. -/
theorem restoreCore {p x y z a b n : A} {w : World P}
    (hp : Ok p) (nz : Free z p) (gx : Good x) (gy : Good y) (gz : Good z)
    (gn : Good n) (xz : x ≠ z) (yz : y ≠ z) (ax : a ≠ x) (az : a ≠ z)
    (ab : a ≠ b) (an : a ≠ n) (xb : x ≠ b) (xn : x ≠ n)
    (mw : inc a b w ∧ ¬inc a n w) :
    ∃ v, rel z w v ∧ B x z (Ev p) v ∧ H x y z (Ev p) v := by
  obtain ⟨u,ru,nu⟩ := hasGap r l hp gx gn ax ab an xn mw xb
  obtain ⟨c,hc,eq⟩ := richList r (negCode 0 (val (slice p x a))) [x,y,z,p]
  have xc : x ≠ c := ne_of_lt (hc x (by simp))
  have yc : y ≠ c := ne_of_lt (hc y (by simp))
  have cz : c ≠ z := ne_of_gt (hc z (by simp))
  have nc : Free c p := (K).nfOfUnused c p hp.1
    (cUsesVarA_of_le (le_of_lt (hc p (by simp))))
  have cc : ∀ s : World P, off c s ↔ Ev (slice p x a) s := by
    intro s
    unfold off Ev
    rw [eq s,neg r]
    exact not_not
  have cu := (eq u).mpr ((neg r _ _ _).mpr nu)
  obtain ⟨v,e,_,f,b0,p0,_⟩ := packed r xc.symm yc.symm u
  have cv := self r e cu
  have hv := takeHullAt r l hp nz gx gy gz ax az xc yc xz yz cz cv cc f b0 p0
  have ho := hp.hullCode gx gy gz xz yz
  have hu := (l.vac c (hullCode p x y z) u v ho.1 ho.2 (nc.hull xc.symm yc.symm cz) e cu).mpr hv
  exact (evHull r _ _ _ _ w).mp ((keep r l ho (freeHull _ _ _ _) ru gx).mpr hu)

end HullAux
open HullAux

/-- The restoration field as a theorem on the underlying marker conjunction. -/
theorem restore (a d h : A) (w : World P) (had : a ≠ d) (hah : a ≠ h)
    (mw : inc (T 0) (T 1) w ∧ ¬inc (T 0) (T 2) w) :
    ∃ v, rel (idx a) w v ∧ B (idx h) (idx a) (fun s => s.has (val (tr a))) v ∧
      H (idx h) (idx d) (idx a) (fun s => s.has (val (tr a))) v := by
  have hp : Ok (tr a) := ⟨cleanTr K a,safeTr a⟩
  have nz : Free (idx a) (tr a) := (K).nfOfUnused _ _ hp.1 (unusedTr a)
  have h0 : (0 : A) < 4 := by simpa using SPA.Recode.rc_lt4 (M := M) 0 (by decide)
  have h1 : (1 : A) < 4 := by simpa using SPA.Recode.rc_lt4 (M := M) 1 (by decide)
  have h2 : (2 : A) < 4 := by simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide)
  exact restoreCore r l hp nz (goodIdx h) (goodIdx d) (goodIdx a) (goodT 2)
    (idx_ne hah.symm) (idx_ne had.symm)
    (idx_ne_T h h0).symm (idx_ne_T a h0).symm
    (fun e => SPA.Recode.pne01' (T_inj e)) (fun e => SPA.Recode.pne02' (T_inj e))
    (idx_ne_T h h1) (idx_ne_T h h2) mw

#check restore
#print axioms HullAux.takeHullAt
#print axioms HullAux.takeHull
#print axioms HullAux.restoreCore
#print axioms restore
end Mid
