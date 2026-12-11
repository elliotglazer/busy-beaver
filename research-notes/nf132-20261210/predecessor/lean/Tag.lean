import Strat
namespace Quine.Shift
variable {V : Type} {N : NF V} (q : Shift N) {γ : Types} {i : Nat}
local infix:50 " ∊ " => N.mem

-- Lift the missing-point shift twice to get disjoint copies of each set,
-- then take the union of one copy of x and the other copy of y.
def image (a v : V) := ∃ u, u ∊ a ∧ q.s u = v
def plain (w a : V) := ∀ v, v ∊ w ↔ q.image a v
def marked (w b : V) := ∀ v, v ∊ w ↔ q.image b v ∨ v = q.z
def inside (x y w : V) := (∃ a, a ∊ x ∧ q.plain w a) ∨ (∃ b, b ∊ y ∧ q.marked w b)
def pair (p x y : V) := ∀ w, w ∊ p ↔ q.inside x y w

theorem imageD (a : T V γ (i+7)) (v : T V γ (i+6)) :
    D N.mem γ (fun e => q.image (a e) (v e)) :=
  D.ex (i+6) ((D.mem (ix 0) a.up).and (q.sd (γ:=push (i+6) γ) (i:=i) (ix 0) v.up))
theorem plainD (w a : T V γ (i+7)) : D N.mem γ (fun e => q.plain (w e) (a e)) :=
  D.all (i+6) ((D.mem (ix 0) w.up).iff (q.imageD a.up (ix 0)))
theorem markedD (w a : T V γ (i+7)) : D N.mem γ (fun e => q.marked (w e) (a e)) :=
  D.all (i+6) ((D.mem (ix 0) w.up).iff ((q.imageD a.up (ix 0)).or (D.eq (ix 0) (par q.z))))
theorem insideD (x y : T V γ (i+8)) (w : T V γ (i+7)) :
    D N.mem γ (fun e => q.inside (x e) (y e) (w e)) :=
  (D.ex (i+7) ((D.mem (ix 0) x.up).and (q.plainD w.up (ix 0)))).or
    (D.ex (i+7) ((D.mem (ix 0) y.up).and (q.markedD w.up (ix 0))))
theorem pairD (p x y : T V γ (i+8)) :
    D N.mem γ (fun e => q.pair (p e) (x e) (y e)) :=
  D.all (i+7) ((D.mem (ix 0) p.up).iff (q.insideD x.up y.up (ix 0)))
theorem plainExists (x : V) : ∃ w, q.plain w x :=
  collect N q.z 6 (q.image x) (fun v => q.imageD (i:=0) (par x) v)
theorem markedExists (x : V) : ∃ w, q.marked w x :=
  collect N q.z 6 (fun v => q.image x v ∨ v = q.z)
    (fun v => (q.imageD (i:=0) (par x) v).or (D.eq v (par q.z)))
theorem pairExists (x y : V) : ∃ p, q.pair p x y :=
  collect N q.z 7 (q.inside x y) (fun w => q.insideD (i:=0) (par x) (par y) w)
theorem imageS (x u : V) : q.image x (q.s u) ↔ u ∊ x := by
  refine ⟨?_, fun h => ⟨u,h,rfl⟩⟩
  rintro ⟨u',h,e⟩
  rwa [←q.inj e]
theorem plainRead {w x : V} (p : q.plain w x) (u : V) : q.s u ∊ w ↔ u ∊ x :=
  (p _).trans (q.imageS x u)
theorem markedRead {w x : V} (p : q.marked w x) (u : V) : q.s u ∊ w ↔ u ∊ x :=
  (p _).trans ⟨fun v => (q.imageS x u).mp (v.resolve_right (q.miss _)),
    fun h => .inl ((q.imageS x u).mpr h)⟩
theorem disjoint {w x y : V} (p : q.plain w x) (m : q.marked w y) : False := by
  obtain ⟨u,_,e⟩ := (p q.z).mp ((m q.z).mpr (.inr rfl))
  exact q.miss u e
theorem readL {p x y : V} (r : q.pair p x y) (a : V) :
    a ∊ x ↔ ∃ w, w ∊ p ∧ q.plain w a := by
  constructor
  · intro h
    obtain ⟨w,g⟩ := q.plainExists a
    exact ⟨w,(r w).mpr (.inl ⟨_,h,g⟩),g⟩
  · rintro ⟨w,h,g⟩
    rcases (r w).mp h with ⟨b,t,v⟩|⟨b,_,v⟩
    · have e : a=b := N.ext fun u => (q.plainRead g u).symm.trans (q.plainRead v u)
      rwa [e]
    · exact (q.disjoint g v).elim
theorem readR {p x y : V} (r : q.pair p x y) (a : V) :
    a ∊ y ↔ ∃ w, w ∊ p ∧ q.marked w a := by
  constructor
  · intro h
    obtain ⟨w,g⟩ := q.markedExists a
    exact ⟨w,(r w).mpr (.inr ⟨_,h,g⟩),g⟩
  · rintro ⟨w,h,g⟩
    rcases (r w).mp h with ⟨b,_,v⟩|⟨b,t,v⟩
    · exact (q.disjoint v g).elim
    · have e : a=b := N.ext fun u => (q.markedRead g u).symm.trans (q.markedRead v u)
      rwa [e]
theorem pairInj {p x y x' y' : V} (g : q.pair p x y) (h : q.pair p x' y') :
    x=x' ∧ y=y' :=
  ⟨N.ext fun a => (q.readL g a).trans (q.readL h a).symm,
   N.ext fun a => (q.readR g a).trans (q.readR h a).symm⟩
theorem pairUnique {p p' x y : V} (g : q.pair p x y) (h : q.pair p' x y) : p=p' :=
  N.ext fun w => (g w).trans (h w).symm
#print axioms Quine.Shift.pairInj
end Quine.Shift
