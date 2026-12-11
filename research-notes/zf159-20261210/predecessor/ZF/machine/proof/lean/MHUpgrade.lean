import MHSplit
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
include r l

theorem keepActive {p c z : A} {w v : World P}
    (hp : Ok p) (nz : Free z p) (cc : ∀ s : World P, off c s ↔ Ev p s)
    (gz : Good z) (e : rel z w v) (cw : w.has c) : v.has c := by
  apply Classical.byContradiction
  intro h
  exact ((cc w).mpr ((keep r l hp nz e gz).mpr ((cc v).mp h))) cw

theorem changeU {p x y c z : A} {w : World P}
    (hp : Ok p) (nz : Free z p) (cc : ∀ s : World P, off c s ↔ Ev p s)
    (gz : Good z) (cw : w.has c)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (h : U x y z w) : U x y c w := by
  intro v e m
  have cv := self r e cw
  have ho := okUCode gz xz yz
  have z0 := (evU r x y z v).mp
    ((l.vac c (uCode x y z) w v ho.1 ho.2 (freeU xc.symm yc.symm cz) e cw).mp
      ((evU r x y z w).mpr h))
  obtain ⟨t,s,ce⟩ := copy r c z v
  have ct := keepActive r l hp nz cc gz s cv
  have bx := (l.bilateral c z x t xc xz ce ct).1
  have by' := (l.bilateral c z y t yc yz ce ct).1
  exact (vm r cz.symm xz.symm s gz).mpr (bx.mpr
    (z0 t s (by'.mp ((vm r cz.symm yz.symm s gz).mp m))))

theorem improveH {p x y a c z : A} {w : World P}
    (hp : Ok p) (nz : Free z p) (gx : Good x) (gy : Good y) (gz : Good z)
    (ax : a ≠ x) (az : a ≠ z)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z) (cz : c ≠ z)
    (cc : ∀ s : World P, off c s ↔ Ev (slice p x a) s)
    (h0 : H x y c (off c) w) : Alt x y c z (Ev p) w := by
  intro t rt mt
  obtain ⟨u,ru,ou,h⟩ := h0 t rt mt
  refine ⟨u,ru,((evSlice r _ _ _ _).mp ((cc u).mp ou)).1,?_⟩
  intro v rv uv
  by_cases xy : x = y
  · apply improveB r l hp gx xc ax cc
    apply h v rv
    subst y
    exact fun _ _ m => m
  have vv : inc x c v := (vm r (Ne.symm xy) yc rv gy).mp ((vm r (Ne.symm xy) yc ru gy).mp mt)
  by_cases cv : v.has c
  · have u0 := changeU r l (hp.slice gx ax) (nz.slice az.symm xz.symm)
      cc gz cv xc yc xz yz cz uv
    exact improveB r l hp gx xc ax cc (h v rv u0)
  · have pv := ((evSlice r _ _ _ _).mp ((cc v).mp cv)).1
    exact carryHit r l hp gx xc ⟨v,l.relRefl x v,pv,vv⟩

/-- At the copy of c in z, each occurrence of the outer incidence
    can change its endpoint independently. The test predicate U was
    moved to z beforehand. -/
theorem changeOuter {x y c z : A} {w : World P} {p : World P → Prop}
    (gx : Good x) (gy : Good y) (cw : w.has c)
    (xc : x ≠ c) (yc : y ≠ c) (xz : x ≠ z) (yz : y ≠ z)
    (e : cp c z w) (b0 : B x c p w) (h0 : Alt x y c z p w) :
    B x z p w ∧ H x y z p w := by
  have eq : ∀ is : List A, c ∉ is → z ∉ is → (∀ i ∈ is, Good i) → ∀ v, path is w v →
      (inc x c v ↔ inc x z v) :=
    fun _ ic iz gs _ h => congrPath r l xc xz ic iz h e cw gs
  constructor
  · intro u f pu
    obtain ⟨v,s,pv,mv⟩ := b0 u f pu
    refine ⟨v,s,pv,(eq [x,x] ?_ ?_ ?_ v ⟨u,f,v,s,rfl⟩).mp mv⟩
    · simp [xc.symm]
    · simp [xz.symm]
    · simp [gx]
  · intro t rt mt
    have t0 := (eq [x] (by simp [xc.symm]) (by simp [xz.symm])
      (by simp [gx]) t ⟨t,rt,rfl⟩).mpr mt
    obtain ⟨u,ru,pu,h⟩ := h0 t rt t0
    refine ⟨u,ru,pu,?_⟩
    intro v rv uv g rg pg
    obtain ⟨d,rd,pd,md⟩ := h v rv uv g rg pg
    refine ⟨d,rd,pd,(eq [x,y,y,x,x] ?_ ?_ ?_ d ⟨t,rt,u,ru,v,rv,g,rg,d,rd,rfl⟩).mp md⟩
    · simp [xc.symm,yc.symm]
    · simp [xz.symm,yz.symm]
    · simp [gx,gy]

#print axioms changeU
#print axioms improveH
#print axioms changeOuter
end HullAux
end Mid
