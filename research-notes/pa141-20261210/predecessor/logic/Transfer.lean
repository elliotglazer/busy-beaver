-- Adapted for the joint 147-state calculus, December 2026.
module
public import Translation
/-! Every unrestricted legacy proof yields a relative theorem.
In particular a refutation activates the new machine. -/
@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Vault

theorem noFlag {a d : Nat} {w v : World} (live : Live w) (r : Rel (lab a) w v)
    (off : ¬w.val (flag d)) : ¬v.val (flag d) :=
  fun h => off (stableKeyFlag a d (admLab a live r) r.rev h)

theorem gate {a d h : Nat} (ad : a ≠ d) (ah : a ≠ h) : Good (tr (OldcAxG a d h)) := by
  intro w hw
  apply phases ad hw
  intro u hu on off
  have na : ¬u.val (lab a) := keyOff hu on (tr a)
  have vm := (guarded (diffLab ad) (diffLab ah) na).1
  obtain ⟨v,r,mat,pt,_⟩ := witness (diffLab ad) (diffLab ah) na
  have hv := admLab a hu r
  -- Keep the output false even after the row move.
  have onv := stableKeyFlag a a hu r on
  have ov := noFlag hu r off
  simp only [OldcAxG,OldcVMQ,OldcCoreQ,OldcLower,OldcUpper,OldcPoint,cF,trI,trQ,trM,tr1]
  rw [u.arrow,u.arrow]
  intro g
  have box := g vm
  have m := r box
  rw [v.arrow,v.arrow,v.arrow] at m
  exfalso; apply hv
  apply m
  · rw [v.box]
    intro y s
    have hy := admLab h hv s
    have oy := noFlag hv s ov
    have ny : ¬y.val (lab a) := keyOff hy (stableKeyFlag h a hv s onv) (tr a)
    rw [y.arrow]
    intro q
    have q' : y.val (cQ (lab a) (lab d)) := by
      rw [y.box]
      intro z l
      exact (keyVal (admLab a hy l) (noFlag hy l oy) (tr d)).mpr (l q)
    exact (rowForces ny (s mat) (fun _ => q')).1
  · rw [v.box]
    intro y s
    have hy := admLab h hv s
    have oy := noFlag hv s ov
    have ny : ¬y.val (lab a) := keyOff hy (stableKeyFlag h a hv s onv) (tr a)
    rw [y.arrow,y.arrow,y.arrow]
    intro g'
    have out : y.val (cN (lab a) (lab h)) :=
      Classical.byContradiction fun nx => hy (g' fun x => (nx x).elim)
    apply Classical.byContradiction
    intro ns
    have d' := (rowForces ny (s mat) (fun f => (ns (f out)).elim)).2
    exact hy (g' fun _ => (keyVal hy oy (tr d)).mp d')
  · exact v.arrow.mpr fun x => (keyVal hv ov (tr d)).mp (proj v (v.arrow.mp pt x))

theorem transfer {x : Nat} (p : OldCGB2Proof x) : Good (tr x) := by
  induction p with
  | ax0 =>
    rw [tr0]; exact fun v _ => v.ax .ax0
  | axA7 a d h b _ =>
    intro w _
    simp only [cAxA7,trI,w.arrow]
    intro f g _
    exact Classical.byContradiction fun n => n (g (f fun t => (n t).elim))
  | axA16 a d h =>
    intro w hw
    simp only [OldcAxA16,cF,trI,trQ,tr1,w.arrow]
    intro p q
    apply Classical.byContradiction
    intro na
    apply hw; apply q
    rw [w.box]
    intro v r
    have m := r p
    rw [v.arrow,v.arrow] at m
    exact m fun qa => (na (r.rev qa)).elim
  | axA5' a d h =>
    intro w hw
    simp only [cAxA5',trI,trQ,w.arrow]
    intro p
    have e := exchange a d (cQ a h) hw
    rw [trQ] at e
    apply e
    rw [w.box]
    exact fun v r => four v (r p)
  | axG a d h e f => exact gate e f
  | mp _ _ ih it =>
    rw [trI] at ih
    exact fun w hw => w.arrow.mp (ih w hw) (it w hw)
  | gen i _ ih =>
    rw [trQ]; intro w hw
    rw [w.box]
    exact fun v r => ih v (admLab i hw r)

theorem refute (h : OldCGB2Inconsistent) : CGB2Inconsistent := by
  have bad := transfer h
  rw [tr1] at bad
  apply via
  intro w
  exact proj w (h:=0) (Classical.byContradiction fun n => n (bad w n))

#print axioms refute
end ConjectureMachines.Zf173.Logic.Vault
