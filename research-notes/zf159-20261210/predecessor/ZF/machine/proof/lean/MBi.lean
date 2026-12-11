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

/- Produce a fresh equivalent formula above any four parameters. -/
include r in
theorem pad (p a b c d : A) : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧
    ∀ w : World P, w.has i ↔ w.has p := by
  obtain ⟨i,hi,e⟩ := rich r p (I (I a b) (I c d))
  have l := lt_trans (left_lt_cIP _ _) hi
  have g := lt_trans (right_lt_cIP _ _) hi
  exact ⟨i,ne_of_gt (lt_trans (left_lt_cIP _ _) l),ne_of_gt (lt_trans (right_lt_cIP _ _) l),
    ne_of_gt (lt_trans (left_lt_cIP _ _) g),ne_of_gt (lt_trans (right_lt_cIP _ _) g),e⟩

include r in
theorem relRefl (i : A) (w : World P) : rel i w w := by
  intro p hp
  apply Classical.byContradiction
  intro np
  let b := both (negCode 0 p) (Q i p)
  have bw : w.has b := (bothEval r w _ _).mpr ⟨(neg r _ _ _).mpr np,hp⟩
  obtain ⟨c,h,ec⟩ := rich r (negCode 0 b) i
  have cb : ∀ s : World P, off c s ↔ s.has b := by
    intro s
    unfold off
    rw [ec s,neg r,not_not]
  obtain ⟨v,rv,_,rz,bz,_⟩ := packed r (ne_of_gt h) (ne_of_gt h) w
  have nv : off c v := fun cv => (cb w).mpr bw (self r (relSymm r rv) cv)
  obtain ⟨t,rt,nt,_⟩ := bz v (relSymm r rz) nv
  have bv := (bothEval r v _ _).mp ((cb v).mp nv)
  have bt := (bothEval r t _ _).mp ((cb t).mp nt)
  exact (neg r t 0 p).mp bt.1 (rt p bv.2)

def see (b : Bool) (x u : A) := if b then L x u else L u x
def side (b : Bool) (x u : A) (w : World P) := ¬w.has (see b x u)

include r
theorem sideFw (b : Bool) {x y u : A} {w : World P} (ux : u ≠ x) (uy : u ≠ y)
    (e : cp x y w) : side b x u w → side b y u w := by
  cases b
  · exact (transfer r ux uy e).1
  · exact (transfer r ux uy e).2

theorem sideVm (b : Bool) {x u i : A} {w v : World P} (ix : i ≠ x) (iu : i ≠ u)
    (t : rel i w v) (g : w.has i) : side b x u w ↔ side b x u v := by
  cases b
  · exact active r iu ix t g
  · exact active r ix iu t g

theorem sideBi (b : Bool) {x y u : A} {w : World P} (ux : u ≠ x) (uy : u ≠ y)
    (e : cp x y w) (gx : w.has x) : side b x u w ↔ side b y u w := by
  refine ⟨sideFw r b ux uy e,?_⟩
  intro by0
  by_cases xy : x = y
  · exact xy.symm ▸ by0
  intro nx
  let g := both (both (negCode 0 (E x y)) x)
    (both (see b x u) (negCode 0 (see b y u)))
  have ge : ∀ s : World P, s.has g ↔
      (cp x y s ∧ s.has x) ∧ (s.has (see b x u) ∧ side b y u s) := by
    intro s; simp only [g,bothEval r,neg r,cp,side]
  have gw : w.has g := (ge w).mpr ⟨⟨e,gx⟩,nx,by0⟩
  -- The proxy d is active both when the discrepancy g holds and when
  -- the positive incidence at x makes its antecedent impossible.
  obtain ⟨d,dx,_,du,_,ed⟩ := pad r (I (see b x u) g) x y u u
  have proxy : ∀ s : World P, s.has d ↔ (s.has (see b x u) → s.has g) :=
    fun s => (ed s).trans (imp r s _ _)
  have dw := (proxy w).mpr (fun _ => gw)
  obtain ⟨p,rp,eyp⟩ := copy r y d w
  have np : p.has (see b x u) := Classical.byContradiction
    (fun hn => (sideVm r b dx du rp dw).mpr hn nx)
  have gp := (proxy p).mp (self r rp dw) np
  have rd := sideFw r b uy du.symm eyp ((ge p).mp gp).2.2
  let g' := both g (both (negCode 0 (E y d)) (negCode 0 (see b d u)))
  have ge' : ∀ s : World P, s.has g' ↔ s.has g ∧ cp y d s ∧ side b d u s := by
    intro s; simp only [g',bothEval r,neg r,cp,side]
  have gp' := (ge' p).mpr ⟨gp,eyp,rd⟩
  obtain ⟨c,cx,cy,_,cd,ec⟩ := pad r (negCode 0 g') x y u d
  have dcg : ∀ s : World P, off c s ↔ s.has g' := by
    intro s
    unfold off
    rw [ec s,neg r,not_not]
  obtain ⟨v,rc,z,rz,b0,ps,edx,_⟩ := packed r cx cd p
  have ncv : off c v := fun cv => (dcg p).mpr gp' (self r (relSymm r rc) cv)
  have gv := (ge' v).mp ((dcg v).mp ncv)
  have xv := ((ge v).mp gv.1).1.2
  obtain ⟨s,rs,ns,ms⟩ := b0 v (relSymm r rz) ncv
  have gs := (ge' s).mp ((dcg s).mp ns)
  have ys := (transfer r cx cy ((ge s).mp gs.1).1.1).2 ms
  have ds := (transfer r cy cd gs.2.1).2 ys
  have dv := (active r dx.symm cx.symm rs xv).mpr ds
  have mz := (transfer r cd cx edx).2 ((active r dx.symm cx.symm rz xv).mp dv)
  have rz' := (sideVm r b dx.symm ux.symm rz xv).mp gv.2.2
  have rx := sideFw r b du.symm ux edx rz'
  obtain ⟨o,ro,no,_⟩ := ps z (relRefl r x z) mz
  have dz := (proxy z).mpr (fun hn => (rx hn).elim)
  have rr := (sideVm r b dx du ro dz).mp rx
  exact rr ((ge o).mp ((ge' o).mp ((dcg o).mp no)).1).2.1

theorem bilateral {x y u : A} {w : World P} (ux : u ≠ x) (uy : u ≠ y)
    (e : cp x y w) (gx : w.has x) :
    (inc x u w ↔ inc y u w) ∧ (inc u x w ↔ inc u y w) :=
  ⟨sideBi r true ux uy e gx,sideBi r false ux uy e gx⟩

#print axioms relRefl
#print axioms bilateral
end Mid
