import MHFree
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

/-- A true and a false incidence force a gap in the slice. -/
theorem hasGap {p x a b n : A} {w : World P}
    (hp : Ok p) (gx : Good x) (gn : Good n)
    (ax : a ≠ x) (ab : a ≠ b) (an : a ≠ n) (xn : x ≠ n)
    (mw : inc a b w ∧ ¬inc a n w) (xb : x ≠ b) :
    ∃ v, rel x w v ∧ ¬Ev (slice p x a) v := by
  apply Classical.byContradiction
  intro bad
  have each : ∀ v, rel x w v → Ev (slice p x a) v :=
    fun v e => Classical.byContradiction (fun h => bad ⟨v,e,h⟩)
  obtain ⟨v,rv,ev⟩ := copy r b x w
  have mv := (transfer r ab ax ev).1 ((vm r ax.symm xb rv gx).mp mw.1)
  have qv := ((evSlice r p x a v).mp (each v rv)).2 mv
  have qw := (keep r l (hp.allInc gx ax) (freeBox _ _) rv gx).mpr qv
  obtain ⟨u,ru,eu⟩ := copy r n x w
  have pu := ((evSlice r p x a u).mp (each u ru)).1
  have mu := (evAllInc r _ _ _ w).mp qw u ru pu
  have nn := (l.bilateral n x a u an ax eu (good r gn u)).2.mpr mu
  exact mw.2 ((vm r ax.symm xn ru gx).mpr nn)

/-- The slice preserves non-emptiness along x. -/
theorem hits {p x a : A} {w : World P}
    (hp : Ok p) (gx : Good x) (ax : a ≠ x)
    (hit : ∃ v, rel x w v ∧ Ev p v) :
    ∃ v, rel x w v ∧ Ev (slice p x a) v := by
  apply Classical.byContradiction
  intro bad
  have qw : Ev (allInc p x a) w := by
    apply (evAllInc r _ _ _ _).mpr
    intro t rt pt
    apply Classical.byContradiction
    intro mt
    exact bad ⟨t,rt,(evSlice r _ _ _ _).mpr ⟨pt,fun m => (mt m).elim⟩⟩
  obtain ⟨v,rv,pv⟩ := hit
  have qv := (keep r l (hp.allInc gx ax) (freeBox _ _) rv gx).mp qw
  exact bad ⟨v,rv,(evSlice r _ _ _ _).mpr ⟨pv,fun _ => qv⟩⟩

theorem carryHit {p x c : A} {w : World P} (hp : Ok p) (gx : Good x) (xc : x ≠ c)
    (hit : ∃ t, rel x w t ∧ Ev p t ∧ inc x c t) : B x c (Ev p) w := by
  have occ : Ev (Poss x (Con p (Pos x c))) w := by
    obtain ⟨t,rt,pt,mt⟩ := hit
    exact (evPoss r _ _ _).mpr ⟨t,rt,(evCon r _ _ _).mpr ⟨pt,(evInc r _ _ _).mpr mt⟩⟩
  intro u ru _
  have h := (keep r l ((hp.con (okPos xc)).poss gx) (freePoss _ _) ru gx).mp occ
  obtain ⟨t,rt,gt⟩ := (evPoss r _ _ _).mp h
  have q := (evCon r _ _ _).mp gt
  exact ⟨t,rt,q.1,(evInc r _ _ _).mp q.2⟩

theorem improveB {p x a c : A} {w : World P}
    (hp : Ok p) (gx : Good x) (xc : x ≠ c) (ax : a ≠ x)
    (cc : ∀ s : World P, off c s ↔ Ev (slice p x a) s)
    (b0 : B x c (off c) w) : B x c (Ev p) w := by
  intro t rt pt
  obtain ⟨d,rd,vd⟩ := hits r l hp gx ax ⟨t,rt,pt⟩
  obtain ⟨u,ru,ou,mu⟩ := b0 d rd ((cc d).mpr vd)
  have pu := ((evSlice r _ _ _ _).mp ((cc u).mp ou)).1
  have h := carryHit r l hp gx xc ⟨u,ru,pu,mu⟩
  have h0 := (keep r l (hp.bCode gx xc) (freeBox _ _) rd gx).mpr ((evB r _ _ _ d).mpr h)
  exact (evB r _ _ _ w).mp h0 t rt pt

#print axioms hasGap
#print axioms hits
#print axioms improveB
end HullAux
end Mid
