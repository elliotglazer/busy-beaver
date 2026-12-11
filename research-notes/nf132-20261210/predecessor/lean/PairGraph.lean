import Tag
namespace Quine
abbrev Total {V : Type} (R : V → V → Prop) := ∀ x, ∃ y, R x y
abbrev Unique {V : Type} (R : V → V → Prop) := ∀ x y z, R x y → R x z → y=z

namespace Shift
variable {V : Type} {N : NF V} (q : Shift N) {γ : Types} {i : Nat}
local infix:50 " ∊ " => N.mem

def raw (F x y : V) := ∃ p, p ∊ F ∧ q.pair p x y
def valid (F : V) := (∀ p, p ∊ F → ∃ x y, q.pair p x y) ∧
    Total (q.raw F) ∧ Unique (q.raw F)
def graph (F : V) (R : V → V → Prop) := ∀ p, p ∊ F ↔ ∃ x y, q.pair p x y ∧ R x y

theorem rawD (F : T V γ (i+9)) (x y : T V γ (i+8)) :
    D N.mem γ (fun e => q.raw (F e) (x e) (y e)) :=
  D.ex (i+8) ((D.mem top F.up).and
    (q.pairD (γ:=push (i+8) γ) (i:=i) top x.up y.up))
theorem validD (F : T V γ (i+9)) : D N.mem γ (fun e => q.valid (F e)) :=
  (D.all (i+8) ((D.mem top F.up).imp (D.ex (i+8) (D.ex (i+8)
    (q.pairD (i:=i) top.up.up top.up top))))).and
    ((D.all (i+8) (D.ex (i+8) (q.rawD F.up.up top.up top))).and
      (D.all (i+8) (D.all (i+8) (D.all (i+8)
        ((q.rawD F.up.up.up top.up.up top.up).imp
          ((q.rawD F.up.up.up top.up.up top).imp (D.eq top.up top)))))))
theorem graphExists (i : Nat) (R : V → V → Prop) (d : Rel N.mem (i+8) R) :
    ∃ F, q.graph F R :=
  collect N q.z (i+8) (fun p => ∃ x y, q.pair p x y ∧ R x y) fun p =>
    D.ex (i+8) (D.ex (i+8) ((q.pairD p.up.up top.up top).and (d top.up top)))
theorem graphUnique {R : V → V → Prop} {F G : V}
    (g : q.graph F R) (h : q.graph G R) : F=G :=
  N.ext fun p => (g p).trans (h p).symm
theorem rawGraph {F : V} {R : V → V → Prop} (g : q.graph F R) (x y : V) :
    q.raw F x y ↔ R x y := by
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨x',y',h',r⟩ := (g p).mp hp
    obtain ⟨u,v⟩ := q.pairInj k h'
    rwa [u,v]
  · intro h
    obtain ⟨p,k⟩ := q.pairExists x y
    exact ⟨p,(g p).mpr ⟨x,y,k,h⟩,k⟩
theorem graphValid {F : V} {R : V → V → Prop} (g : q.graph F R) (t : Total R)
    (u : Unique R) : q.valid F := by
  refine ⟨fun p hp => ?_,fun x => ?_,fun x y z r s =>
    u x y z ((q.rawGraph g x y).mp r) ((q.rawGraph g x z).mp s)⟩
  · obtain ⟨x,y,k,_⟩ := (g p).mp hp
    exact ⟨x,y,k⟩
  · obtain ⟨y,k⟩ := t x
    exact ⟨y,(q.rawGraph g x y).mpr k⟩
theorem graphRaw {F : V} (v : q.valid F) : q.graph F (q.raw F) := by
  intro p
  constructor
  · intro hp
    obtain ⟨x,y,k⟩ := v.1 p hp
    exact ⟨x,y,k,p,hp,k⟩
  · rintro ⟨x,y,k,b,hb,j⟩
    rwa [q.pairUnique k j]

-- Characteristic maps use the two distinct fixed values z and sigma z.
def truth (s x y : V) := (x ∊ s ∧ y=q.z) ∨ (¬x ∊ s ∧ y=q.s q.z)
def chi (s F : V) := q.graph F (q.truth s)
theorem truthD (s : T V γ (i+9)) (x y : T V γ (i+8)) :
    D N.mem γ (fun e => q.truth (s e) (x e) (y e)) :=
  ((D.mem x s).and (D.eq y (par q.z))).or
   ((D.mem x s).neg.and (D.eq y (par (q.s q.z))))
theorem chiD (s F : T V γ (i+9)) : D N.mem γ (fun e => q.chi (s e) (F e)) :=
  D.all (i+8) ((D.mem top F.up).iff (D.ex (i+8) (D.ex (i+8)
   ((q.pairD (i:=i) top.up.up top.up top).and
     (q.truthD s.up.up.up top.up top)))))
theorem chiExists (s : V) : ∃ F, q.chi s F :=
  q.graphExists 0 (q.truth s) fun x y => q.truthD (i:=0) (par s) x y
theorem chiValid {s F : V} (g : q.chi s F) : q.valid F := by
  apply q.graphValid g
  · intro x
    by_cases h : x ∊ s
    · exact ⟨q.z,.inl ⟨h,rfl⟩⟩
    · exact ⟨q.s q.z,.inr ⟨h,rfl⟩⟩
  · intro x y z a b
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rcases b with ⟨p,e⟩|⟨p,e⟩
    · exact r.trans e.symm
    · exact (p l).elim
    · exact (l p).elim
    · exact r.trans e.symm
theorem chiRead {s F : V} (g : q.chi s F) (x : V) : q.raw F x q.z ↔ x ∊ s :=
  (q.rawGraph g _ _).trans ⟨fun h => (h.resolve_right (fun p => q.miss q.z p.2.symm)).1,
    fun h => .inl ⟨h,rfl⟩⟩
theorem chiInj {s t F : V} (g : q.chi s F) (h : q.chi t F) : s=t :=
  N.ext fun x => (q.chiRead g x).symm.trans (q.chiRead h x)
#print axioms Quine.Shift.chiInj
end Shift
end Quine
