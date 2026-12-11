import Basis
import CascadeSelector

namespace Quine.Shift
noncomputable section
open Classical
variable {V : Type} {N : NF V} (q : Shift N) (n : V) {γ : Types} {i : Nat}
local infixl:70 " ⋆ " => q.ap

-- The fixed parameters in the two graph constructions need not be
-- assigned the same levels across separate comprehension instances.
def id145 := q.lam 0 id (fun x y => D.eq x y)
theorem id145Spec (x : V) : q.id145 ⋆ x = x :=
  q.lamSpec 0 id (fun u v => D.eq u v) x

def flag145 (f y : V) := if f ⋆ y=y then q.id145 else q.k n
theorem flag145D (f : T V γ (i+9)) (x y : T V γ (i+8)) :
    D N.mem γ (fun e => q.flag145 n (f e) (x e) = y e) :=
  let t := q.apD f x x
  ((t.and (D.eq (par q.id145) y)).or
    (t.neg.and (D.eq (par (q.k n)) y))).congr fun e => by
      by_cases h : q.ap (f e) (x e) = x e <;> simp [flag145,h,par]
def row145 (f : V) := q.lam 0 (q.flag145 n f)
  (fun x y => q.flag145D n (i:=0) (par f) x y)
theorem row145Spec (f x : V) : q.row145 n f ⋆ x = q.flag145 n f x :=
  q.lamSpec 0 (q.flag145 n f) (fun u v => q.flag145D n (i:=0) (par f) u v) x
theorem row145D (f g : T V γ (i+9)) :
    D N.mem γ (fun e => q.row145 n (f e) = g e) :=
  (D.all (i+8) (D.all (i+8) ((q.apD g.up.up top.up top).iff
    (q.flag145D n f.up.up top.up top)))).congr
    fun e => q.pointwise (v:=g e) (q.row145Spec n (f e))

def Q145 := q.lam 1 (q.row145 n) (fun f g => q.row145D n (i:=0) f g)
theorem Q145Spec (f x : V) :
    q.Q145 n ⋆ f ⋆ x = if f ⋆ x=x then q.id145 else q.k n := by
  unfold Q145
  rw [q.lamSpec 1 (q.row145 n) (fun u v => q.row145D n (i:=0) u v),q.row145Spec]
  rfl
theorem Q145Const (x y : V) :
    q.Q145 n ⋆ q.k x ⋆ y = if x=y then q.id145 else q.k n := by
  rw [q.Q145Spec,q.ka]

def algebra145 : Cascade.Algebra V where
  f := q.ap
  k := q.k
  b := q.abstractor
  q := q.Q145 n
  e := q.id145
  n := n
  nontrivial := ⟨q.s q.z,q.z,q.miss q.z⟩
  ext := q.apExt
  ka := q.ka
  ba := q.sa
  identity := q.id145Spec
  diag x u := by rw [q.Q145Const,ite_eq_left rfl,q.id145Spec]
  off x y h u := by rw [q.Q145Const,ite_eq_right h,q.ka]

-- UniquePoint is the uniqueness of a preimage of the identity element.
theorem point145D (f : T V γ (i+9)) (x : T V γ (i+8)) :
    D N.mem γ (fun e => (q.algebra145 n).UniquePoint (f e) (x e)) :=
  (q.apD f x (par q.id145)).and (D.all (i+8)
    ((q.apD f.up top (par q.id145)).imp (D.eq x.up top)))
theorem graph145D (f g : T V γ (i+9)) :
    D N.mem γ (fun e => (q.algebra145 n).Graph (f e) (g e)) :=
  (D.ex (i+8) ((q.point145D n f.up top).and
      (D.all (i+8) (q.apD g.up.up top top.up)))).or
    ((D.ex (i+8) (q.point145D n f.up top)).neg.and (D.eq g f))

theorem collection145 : (q.algebra145 n).Collection :=
  q.realize 1 (q.algebra145 n).Graph (fun f g => q.graph145D n (i:=0) f g)

theorem select145 : ∃ j, (q.algebra145 n).Select j :=
  q.collection145 n (q.algebra145 n).total (q.algebra145 n).func

#print axioms Quine.Shift.algebra145
#print axioms Quine.Shift.collection145
end
end Quine.Shift
